import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOwners
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7RankTailOwnerOrJointTopClosure

/-!
# The weighted catalogue of the large residual sector

The physical menu of the large residual sector, with the weighted family action
`preE7LargeResidualOrderFamilyAction`. An entry is an ordinary owner with a weighted package, a
`B6`, `Y1`, or `SNS2` owner, or a terminal action of width at least four. This is the catalogue
of `Non2PreE7RankTailNumericalCatalogue`. The `SNS2` entries are indexed by the `SNS2` action
menu, whose owner is unique.

Every subgroup of the large residual set lies in the canonical family of an entry
(`preE7LargeResidualOrder_physical_cover`). A terminal action with an owner accepts no subgroup
(`preE7LargeResidualOrder_terminalAccepted_isEmpty`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu RepeatedMarkerOwnerBound
open LargeSources.Non2UnipotentPrefixFiniteMenu (preE7LargeResidualOrderFamilyAction)

/-- Ordinary owners with a weighted package. -/
abbrev PreE7OrderOwnedIndex (w : ℕ) :=
  Σ k : Fin preE7NoPairNoC3EarlierOwnerCount,
    {U : PreE7NonPairActionClass w //
      Nonempty (PreE7EarlierOrderPackage (preE7NoPairNoC3EarlierOwnerEquiv k) w U)}

/-- The entries of the weighted large residual menu. -/
inductive PreE7LargeResidualOrderIndex (w : ℕ) : Type
  | ordinary : PreE7OrderOwnedIndex w → PreE7LargeResidualOrderIndex w
  | b6 : PreE7B6OwnedIndex w → PreE7LargeResidualOrderIndex w
  | y1 : PreE7Y1OwnedIndex w → PreE7LargeResidualOrderIndex w
  | sns2 : PreE7Sns2MenuIndex w → PreE7LargeResidualOrderIndex w
  | terminal : PreE7NumericalTerminalIndex w → PreE7LargeResidualOrderIndex w
  deriving Fintype

def preE7LargeResidualOrderOwner {w : ℕ} :
    PreE7LargeResidualOrderIndex w → Fin (preE7NoPairNoC3EarlierOwnerCount + 1)
  | .ordinary j => j.1.castSucc
  | .b6 j => j.1.castSucc
  | .y1 j => j.1.castSucc
  | .sns2 _ => preE7Sns2OwnerIndex.castSucc
  | .terminal _ => Fin.last preE7NoPairNoC3EarlierOwnerCount

def preE7LargeResidualOrderActionClass {w : ℕ} :
    PreE7LargeResidualOrderIndex w → PreE7NonPairActionClass w
  | .ordinary j => j.2.1
  | .b6 j => j.2.1
  | .y1 j => j.2.1
  | .sns2 m => m.1
  | .terminal t => t.action

def preE7LargeResidualOrderAction (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    Subgroup (Equiv.Perm (Fin w)) :=
  preE7NonPairAction w (preE7LargeResidualOrderActionClass j)

def preE7LargeResidualOrderPredicate (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    Subgroup (preE7LargeResidualOrderAction w j × Equiv.Perm (Fin b)) → Prop :=
  preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
    (preE7LargeResidualOrderOwner j, preE7LargeResidualOrderActionClass j) b

theorem preE7LargeResidualOrderPredicate_natural (w : ℕ) (j : PreE7LargeResidualOrderIndex w)
    (b : ℕ) :
    FusionOrbitNatural (preE7LargeResidualOrderAction w j)
      (preE7LargeResidualOrderPredicate w j b) :=
  preE7NoPairNoC3CertifiedFirstOwnerPredicate_natural preE7LargeResidualOrderFamilyAction w
    (preE7LargeResidualOrderOwner j, preE7LargeResidualOrderActionClass j) b

theorem preE7LargeResidualOrderPredicate_implies_broad (w : ℕ)
    (j : PreE7LargeResidualOrderIndex w) (b : ℕ)
    (H : Subgroup (preE7LargeResidualOrderAction w j × Equiv.Perm (Fin b))) :
    preE7LargeResidualOrderPredicate w j b H →
      preE7NoPairNoC3BroadActionPredicate w (preE7LargeResidualOrderActionClass j) b H := by
  rintro ⟨⟨⟨hordinary, _⟩, hnoC3⟩, _⟩
  exact ⟨hordinary, hnoC3⟩

private theorem largeResidualOrder_selected_castSucc {w : ℕ}
    (k : Fin preE7NoPairNoC3EarlierOwnerCount) (U : PreE7NonPairActionClass w)
    (h : preE7LargeResidualOrderFamilyAction (preE7NoPairNoC3EarlierOwnerEquiv k) w U) :
    preE7NoPairNoC3SelectedActionEligible preE7LargeResidualOrderFamilyAction w
      (k.castSucc, U) :=
  (preE7NoPairNoC3SelectedActionEligible_castSucc _ k U).2 h

private theorem largeResidualOrder_owner_cell {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ∈ PreE7NoPairNoC3ResidualSubgroupSet n)
    (k : Fin preE7NoPairNoC3EarlierOwnerCount)
    (hfirst :
      ownerOrResidualEligible
          (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction) n
          k.castSucc H ∧
        ∀ j, j < k.castSucc →
          ¬ownerOrResidualEligible
            (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction) n j H)
    (W : PreE7EarlierFamilyOrbit preE7LargeResidualOrderFamilyAction
      (preE7NoPairNoC3EarlierOwnerEquiv k) H)
    (a : PreE7LargeResidualOrderIndex W.width)
    (haction : preE7LargeResidualOrderActionClass a = W.action)
    (haowner : preE7LargeResidualOrderOwner a = k.castSucc) :
    ∃ j : GrowingQuotientPhysicalIndex (ι := PreE7LargeResidualOrderIndex) 3 n,
      H ∈ GrowingQuotientCanonicalFamily 3 n
        preE7LargeResidualOrderAction preE7LargeResidualOrderPredicate j := by
  have hw : Nat.card W.orbit.orbit = W.width := by
    simpa only [Nat.card_fin] using! (Nat.card_congr W.chart).symm
  have hwn : W.width ≤ n := by
    have hcard := Nat.card_le_card_of_injective
      (Subtype.val : W.orbit.orbit → Fin n) Subtype.val_injective
    simpa only [hw, Nat.card_fin] using! hcard
  have hmem : W.width ∈ Finset.Ico 3 (n + 1) :=
    Finset.mem_Ico.mpr ⟨W.width_three, Nat.lt_succ_of_le hwn⟩
  have hold := mem_widthCanonicalFamily_preE7NoPairNoC3FirstOwner
    (ownerOrResidualEligible
      (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction))
    (ownerOrResidualEligible_natural
      (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction)
      (preE7NoPairNoC3EarlierFamilyPredicate_natural preE7LargeResidualOrderFamilyAction))
    H hH.1.1.1.1 hH.2 k.castSucc hfirst W.orbit hw hwn W.action W.chart W.action_eq
  let j : GrowingQuotientPhysicalIndex (ι := PreE7LargeResidualOrderIndex) 3 n :=
    ⟨⟨W.width, hmem⟩, a⟩
  refine ⟨j, ?_⟩
  have hselected := largeResidualOrder_selected_castSucc k W.action W.applies
  have hpredicate :
      preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction W.width
          (k.castSucc, W.action) (n - W.width) =
        preE7NoPairNoC3FirstOwnerPredicate
          (ownerOrResidualEligible
            (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction))
          W.width (k.castSucc, W.action) (n - W.width) := by
    funext L
    simp only [preE7NoPairNoC3CertifiedFirstOwnerPredicate, hselected, and_true]
  change H ∈ FusionWidthCanonicalFamily (preE7LargeResidualOrderAction W.width a) hwn
    (preE7LargeResidualOrderPredicate W.width a (n - W.width))
  rw [← haction, ← haowner] at hold hpredicate
  simpa only [preE7LargeResidualOrderAction, preE7LargeResidualOrderPredicate, hpredicate,
    preE7NonPairFirstOwnerAction] using! hold

/-- Every subgroup of the large residual set lies in the canonical family of an entry. -/
theorem preE7LargeResidualOrder_physical_cover (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ∈ PreE7NoPairNoC3LargeResidualSubgroupSet n) :
    ∃ j : GrowingQuotientPhysicalIndex (ι := PreE7LargeResidualOrderIndex) 3 n,
      H ∈ GrowingQuotientCanonicalFamily 3 n
        preE7LargeResidualOrderAction preE7LargeResidualOrderPredicate j := by
  obtain ⟨hResidual, hnotPacket⟩ := hH
  let Earlier := preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction
  obtain ⟨owner, hownerspec⟩ := firstOwned_exists
    (ownerOrResidualEligible Earlier n) H (ownerOrResidualEligible_cover Earlier H)
  by_cases ho : owner.val < preE7NoPairNoC3EarlierOwnerCount
  · let k : Fin preE7NoPairNoC3EarlierOwnerCount := ⟨owner.val, ho⟩
    have howner_eq : owner = k.castSucc := by apply Fin.ext; rfl
    have hearlier : Earlier n k H := by
      simpa only [howner_eq, ownerOrResidualEligible_castSucc] using! hownerspec.1
    obtain ⟨W⟩ := hearlier
    have hspec : ownerOrResidualEligible Earlier n k.castSucc H ∧
        ∀ j, j < k.castSucc → ¬ownerOrResidualEligible Earlier n j H := by
      simpa only [howner_eq] using! hownerspec
    rcases W.applies with hordinary | hb6 | hy1 | hsns2
    · let a : PreE7OrderOwnedIndex W.width := ⟨k, W.action, hordinary⟩
      exact largeResidualOrder_owner_cell H hResidual k hspec W (.ordinary a) rfl rfl
    · let a : PreE7B6OwnedIndex W.width := ⟨k, W.action, hb6⟩
      exact largeResidualOrder_owner_cell H hResidual k hspec W (.b6 a) rfl rfl
    · let a : PreE7Y1OwnedIndex W.width := ⟨k, W.action, hy1⟩
      exact largeResidualOrder_owner_cell H hResidual k hspec W (.y1 a) rfl rfl
    · have hk : k = preE7Sns2OwnerIndex :=
        preE7NoPairNoC3EarlierOwnerEquiv.injective
          (hsns2.1.trans preE7Sns2OwnerIndex_family.symm)
      let m : PreE7Sns2MenuIndex W.width := ⟨W.action, hsns2.2⟩
      exact largeResidualOrder_owner_cell H hResidual k hspec W (.sns2 m) rfl
        (congrArg Fin.castSucc hk.symm)
  · have howner_eq : owner = Fin.last preE7NoPairNoC3EarlierOwnerCount :=
      Fin.eq_last_of_not_lt ho
    simp only [AllPreE7ViolationOrbitsDegreeThree, not_forall, Classical.not_imp]
      at hnotPacket
    obtain ⟨o, hbad, hcard_ne⟩ := hnotPacket
    let w : ℕ := Nat.card o.orbit
    let outside : OutsideOrbit H := ⟨o, hbad.1, hbad.2.1⟩
    have hw3 : 3 ≤ w := by
      have h := outsideOrbit_card_gt_two H outside
      change 2 < Nat.card o.orbit at h
      omega
    have hw4 : 4 ≤ w := by
      change Nat.card o.orbit ≠ 3 at hcard_ne
      omega
    have hwn : w ≤ n := by
      have hcard := Nat.card_le_card_of_injective
        (Subtype.val : o.orbit → Fin n) Subtype.val_injective
      simpa only [Nat.card_fin] using! hcard
    obtain ⟨i, eO, himage⟩ := Non2TransitiveActionClass.orbit_cover H o rfl hbad.1
    let a : PreE7ActionClass w :=
      ⟨i, isPreE7ActionClass_of_violation H o hbad i eO himage⟩
    let U : PreE7NonPairActionClass w :=
      ⟨a, isPreE7NonPairActionClass_of_violation H hResidual.1.1.1.1 hResidual.1.2
        o hbad rfl hwn i eO himage⟩
    have hmem : w ∈ Finset.Ico 3 (n + 1) :=
      Finset.mem_Ico.mpr ⟨hw3, Nat.lt_succ_of_le hwn⟩
    have hold := mem_widthCanonicalFamily_preE7NoPairNoC3FirstOwner
      (ownerOrResidualEligible Earlier)
      (ownerOrResidualEligible_natural Earlier
        (preE7NoPairNoC3EarlierFamilyPredicate_natural _))
      H hResidual.1.1.1.1 hResidual.2 (Fin.last preE7NoPairNoC3EarlierOwnerCount)
      (by simpa only [← howner_eq] using! hownerspec) o rfl hwn U eO
      (by simpa only [U, a, preE7NonPairAction, preE7Action] using! himage)
    let x : PreE7LargeResidualOrderIndex w := .terminal ⟨U, hw4⟩
    let j : GrowingQuotientPhysicalIndex (ι := PreE7LargeResidualOrderIndex) 3 n :=
      ⟨⟨w, hmem⟩, x⟩
    refine ⟨j, ?_⟩
    have hselected :=
      (preE7NoPairNoC3SelectedActionEligible_last preE7LargeResidualOrderFamilyAction U).2
        (preE7NoPairNoC3TerminalActionEligible_of_violation H o hbad U eO (by
          simpa only [U, a, preE7NonPairAction, preE7Action] using! himage))
    have hpredicate :
        preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) (n - w) =
          preE7NoPairNoC3FirstOwnerPredicate (ownerOrResidualEligible Earlier) w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) (n - w) := by
      funext L
      simp only [preE7NoPairNoC3CertifiedFirstOwnerPredicate, hselected, and_true, Earlier]
    change H ∈ FusionWidthCanonicalFamily (preE7NonPairAction w U) hwn
      (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
        (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) (n - w))
    rw [hpredicate]
    simpa only [preE7NonPairFirstOwnerAction] using! hold

/-- A terminal action with an owner accepts no subgroup. -/
theorem preE7LargeResidualOrder_terminalAccepted_isEmpty {w : ℕ} (U : PreE7NonPairActionClass w)
    (howner : ∃ k : Fin preE7NoPairNoC3EarlierOwnerCount,
      preE7LargeResidualOrderFamilyAction (preE7NoPairNoC3EarlierOwnerEquiv k) w U)
    (b : ℕ) :
    IsEmpty {H : Subgroup (preE7NonPairAction w U × Equiv.Perm (Fin b)) //
      FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
        (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
          (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b) H} := by
  refine ⟨?_⟩
  rintro ⟨H, hfull, hterminal⟩
  obtain ⟨k, hk⟩ := howner
  let G : Subgroup (Equiv.Perm (Fin (w + b))) :=
    relabelSubgroup finSumFinEquiv (H.map (fusionOrbitAction (preE7NonPairAction w U)))
  have howned : preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction
      (w + b) k G := by
    have h := preE7EarlierFamilyPredicate_of_fullDisplayedAction
      preE7LargeResidualOrderFamilyAction U hk H hfull
    simpa only [Equiv.symm_apply_apply, G] using! h
  have hfirst : FirstOwned
      (ownerOrResidualEligible
        (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction) (w + b))
      (Fin.last preE7NoPairNoC3EarlierOwnerCount) G :=
    hterminal.1.1.2
  have hunowned := (firstOwned_ownerOrResidual_last_iff
    (preE7NoPairNoC3EarlierFamilyPredicate preE7LargeResidualOrderFamilyAction) G).mp hfirst
  exact hunowned k howned

end SymmetricSubgroupAsymptotics.OrderMoments

end
