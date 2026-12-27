module

public import SymmetricSubgroupAsymptotics.OrderMoments.JointSourceOrderMoments
public import SymmetricSubgroupAsymptotics.Binary.BinaryOrderSevenCharacterFusion
public import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalZeroCutEntry
public import SymmetricSubgroupAsymptotics.GroupTheory.OriginalCentralCutFusion

@[expose] public section

/-!
# Order-weighted moments of the binary certificates

Each binary certificate bounds its surviving maps by a weight on the source `J`, and the
moments of that weight by the subgroup count of a larger symmetric group, through a
shared-source graph. The graph projects onto `J`, so the same weights, multiplied by `|J|^s`,
are bounded by the order moments. This file states these weighted moments for the
target-order, physical-pair, central-cut, zero-cut and character certificates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The weighted form of `binaryTargetOrder_marker_moment_le`. -/
theorem binaryTargetOrder_marker_orderMoment_le (s a b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * ((2 : ℝ) ^ (a * binaryCharacterRank J)) ^ q) ≤
      orderMoment s (b + q * (2 * a)) := by
  have h := jointSourceHom_orderMoment_le (binaryMarkerFiniteAction a)
    (binaryMarkerFiniteAction_injective a)
    (MonoidHom.id (Multiplicative (Fin a → ZMod 2))) Function.surjective_id s b q
  simpa only [binaryAbelianizationGroupHom_card, Module.finrank_pi,
    Fintype.card_fin, Nat.mul_comm, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The weighted form of `binaryTargetOrderWeight_moment_le`. -/
theorem binaryTargetOrderWeight_orderMoment_le (Q : Type*) [Group Q] (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * (binaryTargetOrderWeight Q J) ^ q) ≤
      orderMoment s (b + q * (2 * Nat.log 2 (Nat.card Q))) := by
  unfold binaryTargetOrderWeight
  exact binaryTargetOrder_marker_orderMoment_le s (Nat.log 2 (Nat.card Q)) b q

/-- The weight one has the order moment itself as its moments. -/
theorem one_orderMoment_eq (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * (1 : ℝ) ^ q) =
      orderMoment s b := by
  rw [orderMoment_eq_fintype_sum]
  simp only [one_pow, mul_one]

namespace BinaryPhysicalPairCertificate

variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))} {N : Subgroup U} [N.Normal]
    (C : SymmetricSubgroupAsymptotics.BinaryPhysicalPairCertificate U N)

/-- The weighted form of `BinaryPhysicalPairCertificate.prefixDegree_moment_le`. -/
theorem prefixDegree_orderMoment_le (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J ^ q) ≤
      orderMoment s (b + q * C.prefixDegree) := by
  have hm := jointSourceEpimorphism_binaryRank_orderMoment_le
    C.momentCover C.momentCover_injective
    (MonoidHom.id C.momentQuotient) Function.surjective_id
    s b C.localCertificate.cutDimension q
  unfold SymmetricSubgroupAsymptotics.BinaryPhysicalPairCertificate.momentWeight
  exact hm

end BinaryPhysicalPairCertificate

namespace BinaryTargetOrderCertificate

variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))} {N : Subgroup U} [N.Normal]
    (C : SymmetricSubgroupAsymptotics.BinaryTargetOrderCertificate U N)

/-- The weighted form of `BinaryTargetOrderCertificate.prefixDegree_moment_le`. -/
theorem prefixDegree_orderMoment_le (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J ^ q) ≤
      orderMoment s (b + q * C.prefixDegree) :=
  binaryTargetOrderWeight_orderMoment_le (U ⧸ N) s b q

end BinaryTargetOrderCertificate

namespace BinaryPairOrderCertificate

variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))} {N : Subgroup U} [N.Normal]
    (C : SymmetricSubgroupAsymptotics.BinaryPairOrderCertificate U N)

/-- The weighted form of `BinaryPairOrderCertificate.prefixDegree_moment_le`. -/
theorem prefixDegree_orderMoment_le (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J ^ q) ≤
      orderMoment s (b + q * C.prefixDegree) := by
  cases C with
  | inl B => exact BinaryPhysicalPairCertificate.prefixDegree_orderMoment_le B s b q
  | inr B => exact BinaryTargetOrderCertificate.prefixDegree_orderMoment_le B s b q

end BinaryPairOrderCertificate

namespace BinaryOrderSevenCharacterCertificate

variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))} {N : Subgroup U} [N.Normal]
    (C : SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate U N)

/-- The weighted form of `BinaryOrderSevenCharacterCertificate.moment_le`. -/
theorem orderMoment_le (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J ^ q) ≤
      orderMoment s (b + q * C.prefixDegree) := by
  cases C with
  | inl B => exact BinaryTargetOrderCertificate.prefixDegree_orderMoment_le B s b q
  | inr B =>
      have h := one_orderMoment_eq s b q
      simp only [SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate.momentWeight,
        SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate.prefixDegree,
        mul_zero, add_zero]
      exact h.le

end BinaryOrderSevenCharacterCertificate

namespace BinaryOrderSevenCharacterSelection

variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))}
    (C : SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterSelection U)

/-- The weighted form of `BinaryOrderSevenCharacterSelection.moment_le`. -/
theorem orderMoment_le (N : {N : Subgroup U // N.Normal}) (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight N J ^ q) ≤
      orderMoment s (b + q * C.prefixDegree N) :=
  BinaryOrderSevenCharacterCertificate.orderMoment_le (C N) s b q

end BinaryOrderSevenCharacterSelection

namespace OriginalCentralCutFusion

variable {B : Type} [Group B] (A : Rep (ZMod 2) B)
    (C : {C : Submodule (ZMod 2) A // C ≤ A.ρ.invariants})

/-- The weighted form of `OriginalCentralCutFusion.momentWeight_moment_le`. -/
theorem momentWeight_orderMoment_le {T : Type*} [Group T] {u : ℕ}
    (ρ : T →* Equiv.Perm (Fin u)) (hρ : Function.Injective ρ)
    (σ : T →* B) (hσ : Function.Surjective σ) (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.momentWeight
          A C J ^ q) ≤
      orderMoment s (b + q * SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.prefixDegree
        A C u) :=
  fusionCentralPrefixWeight_orderMoment_le ρ hρ σ hσ s b (Module.finrank (ZMod 2) C.1) q

end OriginalCentralCutFusion

namespace BinaryPairFrame

variable {X I : Type} {U : Subgroup (Equiv.Perm X)}
    (F : SymmetricSubgroupAsymptotics.BinaryPairFrame U I) (N : Subgroup U) [N.Normal]

/-- The weighted form of `BinaryPairFrame.zeroCutMomentWeight_moment_le`. -/
theorem zeroCutMomentWeight_orderMoment_le [Finite I] (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * F.zeroCutMomentWeight N J ^ q) ≤
      orderMoment s (b + q * Nat.card I) := by
  have h := fusionCentralPrefixWeight_orderMoment_le F.zeroCutTopCover
    F.zeroCutTopCover_injective (F.sectionTopQuotient N)
    (F.sectionTopQuotient_surjective N) s b 0 q
  simpa only [fusionCentralPrefixWeight,
    SymmetricSubgroupAsymptotics.BinaryPairFrame.zeroCutMomentWeight, zero_mul, pow_zero,
    mul_one, mul_zero, add_zero] using h

end BinaryPairFrame

namespace BinaryOriginalZeroCutEntry

variable (h : ℕ) (i : BinaryTransitiveActionClass (Fin (2 * h)))
    (p : RealizedPairing i.representative (Fin (2 ^ (Nat.log 2 h))))
    (N : {N : Subgroup i.representative // N.Normal})

local instance originalNormal : N.1.Normal := N.2

/-- The weighted form of `BinaryOriginalZeroCutEntry.moment_le`. -/
theorem orderMoment_le (b q : ℕ) (s : ℕ) (hpower : h = 2 ^ (Nat.log 2 h)) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        (Nat.card J : ℝ) ^ s * p.chosenFrame.zeroCutMomentWeight N.1 J ^ q) ≤
      orderMoment s (b + q * h) := by
  have hI : Nat.card (Fin (2 ^ (Nat.log 2 h))) = h := by
    rw [Nat.card_fin]
    exact hpower.symm
  simpa only [hI] using BinaryPairFrame.zeroCutMomentWeight_orderMoment_le p.chosenFrame N.1 s b q

end BinaryOriginalZeroCutEntry

end SymmetricSubgroupAsymptotics.OrderMoments

end
