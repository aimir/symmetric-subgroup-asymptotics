import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.SylowNormalizerJoinRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeNativeNormalizerJoin
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeActualNativeEquivalenceLegacy

/-! The normalizer-pair row for J3 at the prime 3, on the model used by `CFSG.Index`. The proof
is the J3 row of the reviewed five-row packet, copied verbatim. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoThreeSylowNormalizerRow
open SolubleSylowNormalizerGeneration SylowNormalizerJoinRow

theorem j3 : SolubleSylowNormalizerPrime CFSG.Models.Presentations.J3.Model 3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Finite CFSG.Blueprint.NativeSporadic.J3 := CFSG.Sporadic.J3.fam_j3_simplicity.1
  -- The carriers are named explicitly: the equivalence carries `Units.instMul` on the native J3,
  -- and unifying it with the group-derived multiplication before the instances are known exceeds
  -- the recursion limit in Lean 4.35.
  exact of_join (G := CFSG.Blueprint.NativeSporadic.J3) (H := CFSG.Models.Presentations.J3.Model)
    (p := 3) JankoThreeActualNativeEquivalenceLegacy.equiv.symm
    JankoThreeNativeNormalizerJoin.installation

end SymmetricSubgroupAsymptotics.JankoThreeSylowNormalizerRow
