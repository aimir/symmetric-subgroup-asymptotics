module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONLevelProductLowerBound
public section
namespace SymmetricSubgroupAsymptotics.ONStrongLevelLowerBound
open CFSG.ONSchreier.Native CFSG.ONSchreier
open CFSG.KS.PCC

-- The Hyp construction is precisely the portion of pointChainOK_of_card'
-- which precedes (and does not use) its cardinal upper-bound hypothesis.
theorem strong_level_product_le_card {n : Nat} (hn : 0 < n)
    {a0 a1 : Array Nat} {W : Array (List Int)} {base : Array Nat}
    (hW : 2 ≤ W.size ∧ W[0]! = [] ∧ W[1]! = [] ∧
      ∀ j < W.size, 2 ≤ j → plettersOK j W[j]! = true)
    (hperm : ∀ j < (strongArrs n a0 a1 W).size,
      pisInv n (strongArrs n a0 a1 W)[j]! (pinvCand n (strongArrs n a0 a1 W)[j]!) = true)
    (hb : ∀ i < base.size, base[i]! < n) :
    (cOrbitSizes n (strongArrs n a0 a1 W) base).prod ≤
      Nat.card (Subgroup.closure ({CFSG.Monster.B.Co2.permOfArr n a0,
        CFSG.Monster.B.Co2.permOfArr n a1} : Set (Equiv.Perm (Fin n)))) := by
  obtain ⟨h2, -, -, hWl⟩ := hW
  obtain ⟨hsz, hS0, hS1, hSw⟩ := strongArrs_facts (n := n) (a0 := a0) (a1 := a1) h2 hWl
  generalize strongArrs n a0 a1 W = S at hsz hS0 hS1 hSw hperm ⊢
  have hinvS : ∀ j < S.size, (pinvs n S)[j]! = pinvCand n S[j]! :=
    fun j hj => getElem!_map' _ _ hj
  have hmem := strong_mem
    (K := Subgroup.closure ({permOfArr n S[0]!, permOfArr n S[1]!} : Set (Equiv.Perm (Fin n))))
    (W := W) hperm
    (fun j _ hj2 => by
      apply Subgroup.subset_closure
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp)
    (fun j hj hj2 => ⟨hWl j (by omega) hj2, hSw j (by omega) hj2⟩)
  have H : Hyp n S base
      (Subgroup.closure ({permOfArr n S[0]!, permOfArr n S[1]!} : Set (Equiv.Perm (Fin n))))
      (fun k => ⟨base[k]! % n, Nat.mod_lt _ hn⟩) :=
    ⟨fun j hj => (prep_permOfArr (hperm j hj)).1,
      fun j hj => by rw [hinvS j hj]; exact (prep_permOfArr (hperm j hj)).2,
      hmem, hb, fun k hk => Nat.mod_eq_of_lt (hb k hk)⟩
  have h := ONLevelProductLowerBound.level_product_le_card H
  rw [hS0, hS1, ← permOfArr_eq, ← permOfArr_eq] at h
  exact h
end SymmetricSubgroupAsymptotics.ONStrongLevelLowerBound
end
