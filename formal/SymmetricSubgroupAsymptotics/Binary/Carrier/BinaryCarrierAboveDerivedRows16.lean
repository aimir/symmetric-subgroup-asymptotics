module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierWordHistory
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierAbelianQuotient
public import SymmetricSubgroupAsymptotics.Binary.PrimeDerivedIntersectionImage
public import SymmetricSubgroupAsymptotics.Binary.PrimeEvaluationKernelOrder
public import SymmetricSubgroupAsymptotics.Binary.JointCapacityRowEnvelope
public import Lean.Elab.Tactic.Omega
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierRank16T
public import SymmetricSubgroupAsymptotics.GroupTheory.PrimeNormalHeadOrder
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierExactOrders16
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierHeadAboveDerived16T
section

@[expose] public section

/-! Exact original quotient fields for the entire above-derived branch.
The only head estimate supplied by the data is an actual original-group
theorem, separately from the proved order and quotient transports. The
normal subgroup and its ambient conjugation are retained in every field.
No numerical normal menu, weights or global coverage is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierAboveDerivedRows

open FullSubdirectGoursat BinaryMarkedGoursatPeel JointCapacityRow

def imageDimension {G : Type*} [Group G] [Finite G] (N : Subgroup G) : ℕ :=
  Module.finrank (ZMod 2) (primeDerivedImage 2 N)

def row (d s e w : ℕ) : JointCapacityRow :=
  ⟨max e w, d + w, e, e, (s - w : ℕ), 0⟩

/-- Every field refers to the same actual factor. Concrete applications
must prove these original-group facts, rather than supply catalogue labels. -/
structure Data (A : BinaryCarrierWord.Factor) (d s e : ℕ) : Prop where
  kernel : (primeAbelianizationGroupMap 2 A.Carrier).ker = commutator A.Carrier
  derivedCard : Nat.card (commutator A.Carrier) = 2 ^ d
  evaluationRank : Module.finrank (ZMod 2) (PrimeAbelianization 2 A.Carrier) = s
  derivedRank : primeDerivedNormalRank 2 A.Carrier = e
  head_bound : ∀ (N : Subgroup A.Carrier) [N.Normal], commutator A.Carrier ≤ N →
    Module.finrank (ZMod 2) (primeRelativeCharacters 2 N) ≤ max e (imageDimension N)

namespace Data

variable {A : BinaryCarrierWord.Factor} {d s e : ℕ} (C : Data A d s e)
include C

theorem imageDimension_le (N : Subgroup A.Carrier) : imageDimension N ≤ s :=
  (Submodule.finrank_le (primeDerivedImage 2 N)).trans_eq C.evaluationRank

theorem original_card : Nat.card A.Carrier = 2 ^ (d + s) := by
  have hc : Module.finrank (ZMod 2) (PrimeCharacters 2 A.Carrier) = s := by
    simpa only [PrimeAbelianization, Subspace.dual_finrank_eq] using C.evaluationRank
  rw [card_eq_prime_pow_of_evaluationKernel_eq 2 C.kernel d C.derivedCard, hc, Nat.add_comm]

theorem normal_card (N : Subgroup A.Carrier) [N.Normal]
    (hDN : commutator A.Carrier ≤ N) : Nat.card N = 2 ^ (d + imageDimension N) := by
  have h := primeDerivedImage_pow_finrank_mul_intersection 2 C.kernel N
  rw [inf_eq_right.mpr hDN, C.derivedCard] at h
  change 2 ^ imageDimension N * 2 ^ d = Nat.card N at h
  rw [pow_add, Nat.mul_comm]
  exact h.symm

theorem quotient_card (N : Subgroup A.Carrier) [N.Normal]
    (hDN : commutator A.Carrier ≤ N) :
    Nat.card (A.Carrier ⧸ N) = 2 ^ (s - imageDimension N) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  rw [C.original_card, C.normal_card N hDN] at h
  apply Nat.eq_of_mul_eq_mul_right
    (pow_pos (by decide : 0 < (2 : ℕ)) (d + imageDimension N))
  calc
    _ = 2 ^ (d + s) := h.symm
    _ = 2 ^ (s - imageDimension N) * 2 ^ (d + imageDimension N) := by
      rw [← pow_add]
      congr 1
      have hw := C.imageDimension_le N
      omega

theorem orderLog_eq (N : NormalAxis A.Carrier) (hDN : commutator A.Carrier ≤ N.1) :
    orderLog N = d + imageDimension N.1 := by
  change Nat.log 2 (Nat.card N.1) = _
  rw [C.normal_card N.1 hDN, Nat.log_pow (by decide)]

theorem centerSlope_eq (N : NormalAxis A.Carrier) (hDN : commutator A.Carrier ≤ N.1) :
    centerSlope N = s - imageDimension N.1 := by
  rw [centerSlope_eq_log_quotient_of_commutator_le N hDN,
    C.quotient_card N.1 hDN, Nat.log_pow (by decide)]

theorem derivedHead_eq (N : NormalAxis A.Carrier) (hDN : commutator A.Carrier ≤ N.1) :
    derivedHead N = e :=
  (derivedHead_eq_of_commutator_le N hDN).trans C.derivedRank

/-- The actual row's order and two quotient slopes are exact. Only its
head and radical-head entries are majorized, on that same original N. -/
theorem actualRow_boundedBy (N : NormalAxis A.Carrier) (hDN : commutator A.Carrier ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := A) N) (row d s e (imageDimension N.1)) := by
  have ha := radicalHead_le_derivedHead_of_evaluation_kernel_le N C.kernel.le
  refine ⟨C.head_bound N.1 hDN, (C.orderLog_eq N hDN).le,
    (C.derivedHead_eq N hDN).le, ha.trans (C.derivedHead_eq N hDN).le, ?_, ?_⟩
  · change (centerSlope N : ℝ) ≤ ((s - imageDimension N.1 : ℕ) : ℝ)
    exact Nat.cast_le.mpr (C.centerSlope_eq N hDN).le
  · change (derivedSlope N : ℝ) ≤ 0
    rw [derivedSlope_eq_zero_of_commutator_le N hDN]
    simp only [Nat.cast_zero, le_refl]

end Data
end SymmetricSubgroupAsymptotics.BinaryCarrierAboveDerivedRows

end
end

end

section

@[expose] public section

/-! Uniform above-derived row bounds for all five literal masters.
The complete derived-normal maximum equals the actual derived head:
the checked centralizer bound supplies one inequality, and the original
derived subgroup itself supplies the other. Existing actual form bounds
control the head of N. No normal catalogue or physical weight is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open FullSubdirectGoursat BinaryMarkedGoursatPeel
open BinaryCarrierAboveDerivedRows JointCapacityRow

namespace BinaryCarrierAboveDerivedRows16T1082

abbrev Original := BinaryCarrierDerivedOrder16T1082.Original

def factor : BinaryCarrierWord.Factor where
  Carrier := Original
  group := inferInstance
  finite := inferInstance
  binary := BinaryCarrierExactOrder16T1082.original_isPGroup

def data : Data factor 4 6 3 where
  kernel := BinaryCarrierDerived16T1082.evaluationKernel_eq_commutator
  derivedCard := by
    simp only [show (2 : ℕ)^4 = 16 from by decide]
    exact BinaryCarrierDerivedOrder16T1082.card_commutator
  evaluationRank := BinaryCarrierExactOrder16T1082.evaluation_finrank
  derivedRank := by
    apply le_antisymm BinaryCarrierRank16T1082.derivedNormalRank_le
    have h : Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) ≤
        primeDerivedNormalRank 2 Original :=
      primeRelativeHead_le_normalHeadMax 2 (commutator Original) (commutator Original) le_rfl
    simpa only [BinaryCarrierDerivedRadical16T1082.relative_character_rank] using h
  head_bound := BinaryCarrierHeadAboveDerived16T1082.head_le_max_three_image

theorem imageDimension_le_six (N : Subgroup Original) : imageDimension N ≤ 6 :=
  data.imageDimension_le N

theorem derivedHead_eq_three (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    derivedHead N = 3 := data.derivedHead_eq N hDN

theorem actualRow_boundedBy (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := factor) N)
      (row 4 6 3 (imageDimension N.1)) := data.actualRow_boundedBy N hDN

end BinaryCarrierAboveDerivedRows16T1082

namespace BinaryCarrierAboveDerivedRows16T1083

abbrev Original := BinaryCarrierDerivedOrder16T1083.Original

def factor : BinaryCarrierWord.Factor where
  Carrier := Original
  group := inferInstance
  finite := inferInstance
  binary := BinaryCarrierExactOrder16T1083.original_isPGroup

def data : Data factor 4 6 3 where
  kernel := BinaryCarrierDerived16T1083.evaluationKernel_eq_commutator
  derivedCard := by
    simp only [show (2 : ℕ)^4 = 16 from by decide]
    exact BinaryCarrierDerivedOrder16T1083.card_commutator
  evaluationRank := BinaryCarrierExactOrder16T1083.evaluation_finrank
  derivedRank := by
    apply le_antisymm BinaryCarrierRank16T1083.derivedNormalRank_le
    have h : Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) ≤
        primeDerivedNormalRank 2 Original :=
      primeRelativeHead_le_normalHeadMax 2 (commutator Original) (commutator Original) le_rfl
    simpa only [BinaryCarrierDerivedRadical16T1083.relative_character_rank] using h
  head_bound := BinaryCarrierHeadAboveDerived16T1083.head_le_max_three_image

theorem imageDimension_le_six (N : Subgroup Original) : imageDimension N ≤ 6 :=
  data.imageDimension_le N

theorem derivedHead_eq_three (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    derivedHead N = 3 := data.derivedHead_eq N hDN

theorem actualRow_boundedBy (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := factor) N)
      (row 4 6 3 (imageDimension N.1)) := data.actualRow_boundedBy N hDN

end BinaryCarrierAboveDerivedRows16T1083

namespace BinaryCarrierAboveDerivedRows16T1084

abbrev Original := BinaryCarrierDerivedOrder16T1084.Original

def factor : BinaryCarrierWord.Factor where
  Carrier := Original
  group := inferInstance
  finite := inferInstance
  binary := BinaryCarrierExactOrder16T1084.original_isPGroup

def data : Data factor 4 6 3 where
  kernel := BinaryCarrierDerived16T1084.evaluationKernel_eq_commutator
  derivedCard := by
    simp only [show (2 : ℕ)^4 = 16 from by decide]
    exact BinaryCarrierDerivedOrder16T1084.card_commutator
  evaluationRank := BinaryCarrierExactOrder16T1084.evaluation_finrank
  derivedRank := by
    apply le_antisymm BinaryCarrierRank16T1084.derivedNormalRank_le
    have h : Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) ≤
        primeDerivedNormalRank 2 Original :=
      primeRelativeHead_le_normalHeadMax 2 (commutator Original) (commutator Original) le_rfl
    simpa only [BinaryCarrierDerivedRadical16T1084.relative_character_rank] using h
  head_bound := BinaryCarrierHeadAboveDerived16T1084.head_le_max_three_image

theorem imageDimension_le_six (N : Subgroup Original) : imageDimension N ≤ 6 :=
  data.imageDimension_le N

theorem derivedHead_eq_three (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    derivedHead N = 3 := data.derivedHead_eq N hDN

theorem actualRow_boundedBy (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := factor) N)
      (row 4 6 3 (imageDimension N.1)) := data.actualRow_boundedBy N hDN

end BinaryCarrierAboveDerivedRows16T1084

namespace BinaryCarrierAboveDerivedRows16T1332

abbrev Original := BinaryCarrierDerivedOrder16T1332.Original

def factor : BinaryCarrierWord.Factor where
  Carrier := Original
  group := inferInstance
  finite := inferInstance
  binary := BinaryCarrierExactOrder16T1332.original_isPGroup

def data : Data factor 6 5 4 where
  kernel := BinaryCarrierDerived16T1332.evaluationKernel_eq_commutator
  derivedCard := by
    simp only [show (2 : ℕ)^6 = 64 from by decide]
    exact BinaryCarrierDerivedOrder16T1332.card_commutator
  evaluationRank := BinaryCarrierExactOrder16T1332.evaluation_finrank
  derivedRank := by
    apply le_antisymm BinaryCarrierRank16T1332.derivedNormalRank_le
    have h : Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) ≤
        primeDerivedNormalRank 2 Original :=
      primeRelativeHead_le_normalHeadMax 2 (commutator Original) (commutator Original) le_rfl
    simpa only [BinaryCarrierDerivedRadical16T1332.relative_character_rank] using h
  head_bound := BinaryCarrierHeadAboveDerived16T1332.head_le_max_four_image

theorem imageDimension_le_five (N : Subgroup Original) : imageDimension N ≤ 5 :=
  data.imageDimension_le N

theorem derivedHead_eq_four (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    derivedHead N = 4 := data.derivedHead_eq N hDN

theorem actualRow_boundedBy (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := factor) N)
      (row 6 5 4 (imageDimension N.1)) := data.actualRow_boundedBy N hDN

end BinaryCarrierAboveDerivedRows16T1332

namespace BinaryCarrierAboveDerivedRows16T1547

abbrev Original := BinaryCarrierDerivedOrder16T1547.Original

def factor : BinaryCarrierWord.Factor where
  Carrier := Original
  group := inferInstance
  finite := inferInstance
  binary := BinaryCarrierExactOrder16T1547.original_isPGroup

def data : Data factor 6 6 3 where
  kernel := BinaryCarrierDerived16T1547.evaluationKernel_eq_commutator
  derivedCard := by
    simp only [show (2 : ℕ)^6 = 64 from by decide]
    exact BinaryCarrierDerivedOrder16T1547.card_commutator
  evaluationRank := BinaryCarrierExactOrder16T1547.evaluation_finrank
  derivedRank := by
    apply le_antisymm BinaryCarrierRank16T1547.derivedNormalRank_le
    have h : Module.finrank (ZMod 2) (primeRelativeCharacters 2 (commutator Original)) ≤
        primeDerivedNormalRank 2 Original :=
      primeRelativeHead_le_normalHeadMax 2 (commutator Original) (commutator Original) le_rfl
    simpa only [BinaryCarrierDerivedRadical16T1547.relative_character_rank] using h
  head_bound := BinaryCarrierHeadAboveDerived16T1547.head_le_max_three_image

theorem imageDimension_le_six (N : Subgroup Original) : imageDimension N ≤ 6 :=
  data.imageDimension_le N

theorem derivedHead_eq_three (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    derivedHead N = 3 := data.derivedHead_eq N hDN

theorem actualRow_boundedBy (N : NormalAxis Original) (hDN : commutator Original ≤ N.1) :
    BoundedBy (BinaryCarrierWord.actualRow (A := factor) N)
      (row 6 6 3 (imageDimension N.1)) := data.actualRow_boundedBy N hDN

end BinaryCarrierAboveDerivedRows16T1547

end SymmetricSubgroupAsymptotics

end
end

end
