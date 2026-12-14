module

public import CFSG.Certificates.Kernel.Spor.PointChainCard

public section

namespace SymmetricSubgroupAsymptotics.ONLevelProductLowerBound

open CFSG.ONSchreier.Native

-- Extracted from the lower-bound calculation in SKT.sizes_eq_of_card.
-- No completeness, residual-sifting, faithful-base, or upper-bound premise.
theorem level_product_le_card {n : Nat} {S : Array (Array Nat)} {base : Array Nat}
    {G : Subgroup (Equiv.Perm (Fin n))} {B : Nat → Fin n}
    (H : CFSG.KS.PCC.Hyp n S base G B) :
    (cOrbitSizes n S base).prod ≤ Nat.card G := by
  have hsub : ∀ l < base.size,
      (CFSG.KS.PCC.lv n S base l).pts.size ≤
        (MulAction.orbit (CFSG.KS.PCC.Gs G B l) (B l)).ncard := by
    intro l hl
    rw [← CFSG.KS.PCC.Dset_card H hl, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx => CFSG.KS.PCC.Dset_sub H hl x hx
  have hGs : 0 < Nat.card (CFSG.KS.PCC.Gs G B base.size) := Nat.card_pos
  rw [CFSG.KS.PCC.cOrbitSizes_prod]
  calc
    (∏ l ∈ Finset.range base.size, (CFSG.KS.PCC.lv n S base l).pts.size)
        ≤ ∏ l ∈ Finset.range base.size,
          (MulAction.orbit (CFSG.KS.PCC.Gs G B l) (B l)).ncard :=
      Finset.prod_le_prod fun l hl => hsub l (Finset.mem_range.1 hl)
    _ ≤ (∏ l ∈ Finset.range base.size,
          (MulAction.orbit (CFSG.KS.PCC.Gs G B l) (B l)).ncard) *
          Nat.card (CFSG.KS.PCC.Gs G B base.size) := Nat.le_mul_of_pos_right _ hGs
    _ = Nat.card G := (CFSG.KS.PCC.card_chain G B base.size).symm

end SymmetricSubgroupAsymptotics.ONLevelProductLowerBound

end
