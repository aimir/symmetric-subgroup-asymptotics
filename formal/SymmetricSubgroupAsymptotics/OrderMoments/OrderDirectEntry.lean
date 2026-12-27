module

public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryCertificateOrderMoments
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderUnion
public import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalWeightedPartialSelection

@[expose] public section

/-!
# Direct entries with order-weighted moments

A `BinaryOriginalWeightedDirectEntry` bounds the surviving maps on one normal axis by a
weight on the source, and the moments of that weight by subgroup counts. An
`OrderDirectEntry` also bounds the moments of the same weight, multiplied by `|J|^s`, by the
order moments. The pair, character and transport constructors keep this bound.

An `OrderPartialSelection` chooses such an entry on every active axis. Its unweighted part is
a `BinaryOriginalWeightedPartialSelection`, so the envelopes, prefix bounds and gaps are the
ones proved there.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

theorem orderMoment_nonneg (s b : ℕ) : 0 ≤ orderMoment s b :=
  finsum_nonneg fun _ => by positivity

/-- A direct entry whose moment weight also has order-weighted moments. -/
structure OrderDirectEntry {h : ℕ} (U : Subgroup (Equiv.Perm (Fin (2*h))))
    (N : Subgroup U) [N.Normal] extends BinaryOriginalWeightedDirectEntry U N where
  orderMoment_le : ∀ s b q : ℕ,
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * momentWeight J ^ q) ≤
      orderMoment s (b + q * prefixDegree)

namespace OrderDirectEntry

variable {h : ℕ} {U : Subgroup (Equiv.Perm (Fin (2*h)))} {N : Subgroup U} [N.Normal]

/-- The weighted form of `BinaryOriginalWeightedDirectEntry.transport`. -/
def transport {V : Subgroup (Equiv.Perm (Fin (2*h)))} {M : Subgroup V} [M.Normal]
    (e : U ≃* V) (hM : N.map e.toMonoidHom = M) (E : OrderDirectEntry U N) :
    OrderDirectEntry V M where
  toBinaryOriginalWeightedDirectEntry :=
    BinaryOriginalWeightedDirectEntry.transport e hM E.toBinaryOriginalWeightedDirectEntry
  orderMoment_le := E.orderMoment_le

/-- The weighted form of `BinaryOriginalWeightedDirectEntry.ofPair`. -/
def ofPair (hU : IsPGroup 2 U)
    (C : SymmetricSubgroupAsymptotics.BinaryPhysicalPairCertificate U N)
    (heven : Even C.localCertificate.coverDegree) : OrderDirectEntry U N where
  toBinaryOriginalWeightedDirectEntry := BinaryOriginalWeightedDirectEntry.ofPair hU C heven
  orderMoment_le := BinaryPhysicalPairCertificate.prefixDegree_orderMoment_le C

/-- The weighted form of `BinaryOriginalWeightedDirectEntry.ofOrderSevenCharacter`. -/
def ofOrderSevenCharacter (hh : 0 < h) (hU : IsPGroup 2 U)
    (C : SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate U N) :
    OrderDirectEntry U N where
  toBinaryOriginalWeightedDirectEntry :=
    BinaryOriginalWeightedDirectEntry.ofOrderSevenCharacter hh hU C
  orderMoment_le := BinaryOrderSevenCharacterCertificate.orderMoment_le C

end OrderDirectEntry

/-- A normalizer-natural set of normal axes, with an entry that has order-weighted moments on
every active axis. -/
structure OrderPartialSelection {h : ℕ} (U : Subgroup (Equiv.Perm (Fin (2*h)))) where
  Active : Subgroup U → Prop
  active_natural : ∀ c : Subgroup.normalizer
      (U : Set (Equiv.Perm (Fin (2*h)))), ∀ N,
    Active N → Active (N.map (U.normalizerMonoidHom c).toMonoidHom)
  entry : ∀ N : {N : Subgroup U // N.Normal}, Active N.1 → OrderDirectEntry U N.1

namespace OrderPartialSelection

variable {h : ℕ} {U : Subgroup (Equiv.Perm (Fin (2*h)))} (C : OrderPartialSelection U)

/-- The unweighted selection with the same active axes and entries. -/
def toPartial : BinaryOriginalWeightedPartialSelection U where
  Active := C.Active
  active_natural := C.active_natural
  entry := fun N hN => (C.entry N hN).toBinaryOriginalWeightedDirectEntry

/-- The weighted form of `BinaryOriginalWeightedPartialSelection.moment_le`, first moment. -/
theorem firstOrderMoment_le (N : {N : Subgroup U // N.Normal}) (s b : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.toPartial.momentWeight N J) ≤
      orderMoment s (b + C.toPartial.prefixDegree N) := by
  by_cases hN : C.Active N.1
  · have hm := (C.entry N hN).orderMoment_le s b 1
    simp only [pow_one, one_mul] at hm
    have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)),
        C.toPartial.momentWeight N J = (C.entry N hN).momentWeight J := by
      intro J
      change (if hN' : C.Active N.1 then (C.entry N hN').momentWeight J else 0) = _
      rw [dif_pos hN]
    have hp : C.toPartial.prefixDegree N = (C.entry N hN).prefixDegree := by
      change (if hN' : C.Active N.1 then (C.entry N hN').prefixDegree else 0) = _
      rw [dif_pos hN]
    simp only [hw, hp]
    exact hm
  · have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)), C.toPartial.momentWeight N J = 0 := by
      intro J
      change (if hN' : C.Active N.1 then (C.entry N hN').momentWeight J else 0) = _
      rw [dif_neg hN]
    simp only [hw, mul_zero, Finset.sum_const_zero]
    exact orderMoment_nonneg s _

end OrderPartialSelection

end SymmetricSubgroupAsymptotics.OrderMoments

end
