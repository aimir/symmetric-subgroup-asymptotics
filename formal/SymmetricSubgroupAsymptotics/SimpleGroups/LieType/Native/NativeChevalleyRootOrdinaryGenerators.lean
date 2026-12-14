module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FiniteHomFamilyOrdinaryGenerators
public import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGroupBinaryOrderGenerators
public import CFSG.Blueprint.ChevalleyPinnedLemmas
public import CFSG.LieType.Chevalley.SylowOpposition
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Actual native signed-simple-root parameter homomorphisms yield ordinary
finite generating sets. This is not a two-generation assertion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.NativeChevalleyRootOrdinaryGenerators
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

 def parameterHom (τ : Tag) (K : Type) [Field K] (neg : Bool) (i : Fin τ.rank) :
    Multiplicative K →* adjointGroup τ K where
  toFun a := if neg then ⟨yUnit τ K i a.toAdd, yUnit_mem_adjointGroup i _⟩
    else ⟨xUnit τ K i a.toAdd, xUnit_mem_adjointGroup i _⟩
  map_one' := by
    cases neg <;> apply Subtype.ext
    · exact Units.ext (xOp_zero i)
    · exact Units.ext (yOp_zero i)
  map_mul' a b := by
    cases neg <;> apply Subtype.ext
    · exact Units.ext (xOp_mul_xOp (upTransport τ) i a.toAdd b.toAdd).symm
    · exact Units.ext (yOp_mul_yOp (downTransport τ) i a.toAdd b.toAdd).symm

 theorem parameter_ranges_generate (τ : Tag) (K : Type) [Field K] :
    (⨆ j : Bool × Fin τ.rank, (parameterHom τ K j.1 j.2).range) = ⊤ := by
  let U : Subgroup (adjointGroup τ K) :=
    ⨆ j : Bool × Fin τ.rank, (parameterHom τ K j.1 j.2).range
  have hmap : U.map (adjointGroup τ K).subtype = adjointGroup τ K := by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact y.property
    · apply (Subgroup.closure_le _).mpr
      rintro g ⟨i,c,hg | hg⟩
      · have he : g = xUnit τ K i c := Units.ext hg
        subst g
        exact ⟨parameterHom τ K false i (Multiplicative.ofAdd c),
          (show (parameterHom τ K false i).range ≤ U from
            le_iSup_of_le (false,i) le_rfl)
            ⟨Multiplicative.ofAdd c,rfl⟩,rfl⟩
      · have he : g = yUnit τ K i c := Units.ext hg
        subst g
        exact ⟨parameterHom τ K true i (Multiplicative.ofAdd c),
          (show (parameterHom τ K true i).range ≤ U from
            le_iSup_of_le (true,i) le_rfl)
            ⟨Multiplicative.ofAdd c,rfl⟩,rfl⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ U.map (adjointGroup τ K).subtype := by
    rw [hmap]
    exact x.property
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y=x) ▸ hy

 theorem genRank_le_twice_rank_log (τ : Tag) (K : Type) [Field K] [Finite K] :
    MarkedC4.genRank (adjointGroup τ K) ≤ (2*τ.rank)*Nat.log 2 (Nat.card K) := by
  letI := finite_modGL (τ := τ) (K := K)
  have hr : MarkedC4.genRank (Multiplicative K) ≤ Nat.log 2 (Nat.card K) := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    have hh := FiniteGroupBinaryOrderGenerators.two_pow_genRank_le_card (Multiplicative K)
    have hc : Nat.card (Multiplicative K) = Nat.card K := Nat.card_congr Multiplicative.toAdd
    rwa [hc] at hh
  have hh := FiniteHomFamilyOrdinaryGenerators.genRank_le_sum
    (fun _ : Bool × Fin τ.rank => Multiplicative K)
    (fun j => parameterHom τ K j.1 j.2) (parameter_ranges_generate τ K)
  apply hh.trans
  calc
    _ ≤ ∑ _j : Bool × Fin τ.rank, Nat.log 2 (Nat.card K) :=
      Finset.sum_le_sum (fun _ _ => hr)
    _ = (2*τ.rank)*Nat.log 2 (Nat.card K) := by simp

end SymmetricSubgroupAsymptotics.NativeChevalleyRootOrdinaryGenerators
