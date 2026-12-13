import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.SylowNormalizerJoinRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLJ4HeisLocalNormalizerDispatch
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldJankoFourOriginalNativeNormalizerEquivalences
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.McLaughlinActualNativeEquivalenceLegacy

/-! The normalizer-pair rows for J4 at the prime 11 and McL at the prime 5, on the models used by
`CFSG.Index`, from `McLJ4HeisLocalNormalizerDispatch` and the equivalences with the native groups.

The step from a union to a join is proved for variable groups (`of_closure`) and applied with every
carrier and instance named: the native groups are groups of units whose equivalences carry
`Units.instMul`, and inferring the carriers from such an equivalence exceeds Lean 4.35's limits (as
for J3, `JankoThreeSylowNormalizerRow`, and HS). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoFourMcLSylowNormalizerRows
open SolubleSylowNormalizerGeneration SylowNormalizerJoinRow

private theorem of_closure {G H : Type} [Group G] [Group H] [Finite G] {p : ℕ} [Fact p.Prime]
    (e : G ≃* H)
    (h : ∃ P : Sylow p G, Group.IsSolvable (Subgroup.normalizer (P : Set G)) ∧
      ∃ g : G, Subgroup.closure (((Subgroup.normalizer (P : Set G)) : Set G) ∪
        ((Subgroup.normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom : Set G)) = ⊤) :
    SolubleSylowNormalizerPrime H p := by
  obtain ⟨P, hs, g, hg⟩ := h
  exact of_join e ⟨P, hs, g, by simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hg⟩

theorem j4 : SolubleSylowNormalizerPrime CFSG.Models.Presentations.J4.Model 11 :=
  @of_closure CFSG.Blueprint.NativeSporadic.J4 CFSG.Models.Presentations.J4.Model inferInstance
    inferInstance CFSG.Sporadic.J4.fam_j4_simplicity.1 11 ⟨by norm_num⟩
    HeldJankoFourOriginalNativeNormalizerEquivalences.j4.symm
    McLJ4HeisLocalNormalizerDispatch.installation_j4

theorem mcl : SolubleSylowNormalizerPrime CFSG.Models.Presentations.McL.Model 5 :=
  @of_closure CFSG.Blueprint.NativeSporadic.McL CFSG.Models.Presentations.McL.Model inferInstance
    inferInstance CFSG.Sporadic.McL.fam_mcl_simplicity.1 5 ⟨Nat.prime_five⟩
    McLaughlinActualNativeEquivalenceLegacy.equiv.symm
    McLJ4HeisLocalNormalizerDispatch.installation_mcl

end SymmetricSubgroupAsymptotics.JankoFourMcLSylowNormalizerRows
