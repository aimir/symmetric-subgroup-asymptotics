import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerTwoOvergroupsJoin
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeSevenLocalCore
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.SolvableCardEighteen

/-! Actual Held Sylow7 normalizer: order6174, quotient18, and a proved
full-normalizer overgroup cover. No cyclic-pair or recognition input. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldSevenNativeNormalizerPair
abbrev Model := CFSG.Blueprint.NativeSporadic.He

/-- The two literal names have the same carrier; isolate only this reduction
from the substantial normalizer proof. No group recognition is involved. -/
private def carrierEquiv : Model ≃* CFSG.Blueprint.NativeSporadic.Carrier .He := by
  set_option maxRecDepth 4096 in
    exact MulEquiv.refl Model
attribute [local irreducible] carrierEquiv

theorem normalizer_soluble (P : Sylow 7 Model) :
    Group.IsSolvable (Subgroup.normalizer (P : Set Model)) := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let N := Subgroup.normalizer (P : Set Model)
  let Q : Sylow 7 N := P.subtype Subgroup.le_normalizer
  let S : Subgroup N := Q
  letI : S.Normal := by
    change ((P : Subgroup Model).subgroupOf N).Normal
    exact (P : Subgroup Model).normal_in_normalizer
  letI : Group.IsNilpotent S := Q.isPGroup'.isNilpotent
  letI : Group.IsSolvable S := inferInstance
  have hP : Nat.card (P : Subgroup Model) = 343 := by
    rw [Sylow.card_eq_multiplicity P, CFSG.Sporadic.He.card_He,
      SymmetricSubgroupAsymptotics.HeSevenLocalCore.factorization_eq_of_pow_dvd
        (e := 3) Nat.prime_seven (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hN : Nat.card N = 6174 :=
    (@SymmetricSubgroupAsymptotics.HeSevenLocalCore.normalizer_sylow_seven_he
      Model (inferInstance : Group Model) (inferInstance : Finite Model) carrierEquiv P).1
  have hS : Nat.card S = 343 := by
    change Nat.card ((P : Subgroup Model).subgroupOf N) = 343
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show (P : Subgroup Model) ≤ N from Subgroup.le_normalizer)).toEquiv]
    exact hP
  have hindex : S.index = 18 := by
    have h := S.card_mul_index
    rw [hS, hN] at h
    omega
  have hquot : Nat.card (N ⧸ S) = 18 := by
    rw [← Subgroup.index_eq_card]
    exact hindex
  letI : Group.IsSolvable (N ⧸ S) := SolvableCardEighteen.solvable hquot
  exact Group.isSolvable_of_subgroup_quotient S

theorem installation :
    ∃ P : Sylow 7 Model,
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) ∧
        ∃ g : Model, Subgroup.normalizer (P : Set Model) ⊔
          (Subgroup.normalizer (P : Set Model)).map
            (MulAut.conj g).toMonoidHom = ⊤ := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 Model := default
  let N := Subgroup.normalizer (P : Set Model)
  have hc :=
    (@SymmetricSubgroupAsymptotics.HeSevenLocalCore.normalizer_sylow_seven_he
      Model (inferInstance : Group Model) (inferInstance : Finite Model) carrierEquiv P).2
  by_cases htop : N = ⊤
  · refine ⟨P, normalizer_soluble P, 1, ?_⟩
    change N ⊔ N.map (MulAut.conj (1 : Model)).toMonoidHom = ⊤
    rw [htop]
    exact top_sup_eq _
  obtain ⟨g, hg⟩ :=
    SylowNormalizerTwoOvergroupsJoin.exists_normalizer_join_conjugate_eq_top
      P N N le_rfl le_rfl htop htop (by
        intro Y hY
        rcases hc Y hY with heq | heq
        · exact Or.inl heq
        · exact Or.inr (Or.inr (Or.inr heq)))
  exact ⟨P, normalizer_soluble P, g, hg⟩
end SymmetricSubgroupAsymptotics.HeldSevenNativeNormalizerPair
