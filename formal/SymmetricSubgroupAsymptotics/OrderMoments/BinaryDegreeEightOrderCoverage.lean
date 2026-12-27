module

public import SymmetricSubgroupAsymptotics.OrderMoments.OrderDirectEntry
public import SymmetricSubgroupAsymptotics.Binary.Degree.BinaryDegreeEightDirectEntryCoverage

@[expose] public section

/-!
# Degree-eight direct coverage with order-weighted entries

The weighted form of `BinaryDegreeEightDirectEntryCoverage`. Every normal axis of a
transitive binary action of degree eight has a direct entry with order-weighted moments, or
one of the carrier routes. The entries are the installed pair certificates, with their proved
even cover degrees, and the character rows. Parity is taken from the original file.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open scoped Classical Pointwise

namespace SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderCoverage

open SymmetricSubgroupAsymptotics
open BinaryActionRegistry8
open BinaryNormalCoverage8
open BinaryDegreeEightPhysicalAnalyticClosure

/-- The order-weighted direct interface on eight points. -/
abbrev OrderEntry8 (U : Subgroup (Equiv.Perm (Fin 8)))
    (N : Subgroup U) [N.Normal] :=
  @OrderDirectEntry 4 U N inferInstance

/-- The weighted form of `BinaryDegreeEightDirectEntryCoverage.WeightedFiniteEntry8`. -/
def OrderFiniteEntry8 (U : Subgroup (Equiv.Perm (Fin 8)))
    (N : Subgroup U) [N.Normal] : Prop :=
  Nonempty (OrderEntry8 U N) ∨
    ∃ e : Fin 3, (binaryEightTransportChart e).source = U ∧
      (binaryEightTransportChart e).axis = N.map U.subtype

/-- The weighted form of `BinaryDegreeEightDirectEntryCoverage.ofInstalledPair`. -/
def ofInstalledPair {U : Subgroup (Equiv.Perm (Fin 8))}
    (hU : IsPGroup 2 U) {k r : ℕ} (F : BinaryPairFrame U (Fin k))
    (generators : Fin r → U)
    (generators_full : Subgroup.closure (Set.range generators) = ⊤)
    {N : Subgroup U} [N.Normal]
    (C : BinaryPairLocalCertificate generators F.top N)
    (hwidth : C.width = Nat.card (Fin 8))
    (heven : Even C.coverDegree) : OrderEntry8 U N :=
  OrderDirectEntry.ofPair (h := 4) hU
    (SymmetricSubgroupAsymptotics.BinaryPhysicalPairCertificate.ofLocal F generators
      generators_full C hwidth) heven

/-- The weighted form of `BinaryDegreeEightDirectEntryCoverage.ofCharacter`. -/
def ofCharacter {U : Subgroup (Equiv.Perm (Fin 8))}
    (hU : IsPGroup 2 U) {N : Subgroup U} [N.Normal]
    (C : BinaryNormalCharacterCriterion (U ⧸ N) 8) : OrderEntry8 U N :=
  OrderDirectEntry.ofOrderSevenCharacter (h := 4)
    (by decide) hU
    (.inr (C.toSevenOfSmallWidth (Or.inr (Or.inl rfl))))

/-! ## The eighteen nonbase action representatives -/

namespace T1
open BinaryPairInstalled8T1

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T1.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T1

namespace T2
open BinaryPairInstalled8T2

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T2.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T2

namespace T3
open BinaryPairInstalled8T3

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T3.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T3

namespace T4
open BinaryPairInstalled8T4

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T4.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T4

namespace T5
open BinaryPairInstalled8T5

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T5.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T5

namespace T6
open BinaryPairInstalled8T6

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T6.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T6

namespace T7
open BinaryPairInstalled8T7

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T7.physical_cover_even j)⟩
  · have hi0 : i = 0 := by simpa [residualIndices] using! hi
    subst i
    cases he
    exact Or.inl ⟨ofCharacter original_isPGroup
      BinaryNormalCharacters8T7.N0.physicalCriterion⟩

end T7

namespace T8
open BinaryPairInstalled8T8

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T8.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T8

namespace T9
open BinaryPairInstalled8T9

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T9.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T9

namespace T10
open BinaryPairInstalled8T10

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,_he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T10.physical_cover_even j)⟩
  · exfalso
    simpa [residualIndices] using! hi

end T10

namespace T11
open BinaryPairInstalled8T11

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T11.physical_cover_even j)⟩
  · have hi0 : i = 0 := by simpa [residualIndices] using! hi
    subst i
    cases he
    exact Or.inl ⟨ofCharacter original_isPGroup
      BinaryNormalCharacters8T11.N0.physicalCriterion⟩

end T11

namespace T15
open BinaryPairInstalled8T15

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T15.physical_cover_even j)⟩
  · have hi0 : i = 0 := by simpa [residualIndices] using! hi
    subst i
    cases he
    exact Or.inl ⟨ofCharacter original_isPGroup
      BinaryNormalCharacters8T15.N0.physicalCriterion⟩

end T15

namespace T16
open BinaryPairInstalled8T16

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T16.physical_cover_even j)⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [residualIndices] using! hi
    rcases hi01 with rfl | rfl
    · cases he
      exact Or.inl ⟨ofCharacter original_isPGroup
        BinaryNormalCharacters8T16.N0.physicalCriterion⟩
    · cases he
      exact Or.inr ⟨0,BinaryNormalTransport8T16.source_eq,
        BinaryNormalTransport8T16.axis_eq⟩

end T16

namespace T17
open BinaryPairInstalled8T17

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T17.physical_cover_even j)⟩
  · have hi0 : i = 0 := by simpa [residualIndices] using! hi
    subst i
    cases he
    exact Or.inl ⟨ofCharacter original_isPGroup
      BinaryNormalCharacters8T17.N0.physicalCriterion⟩

end T17

namespace T19
open BinaryPairInstalled8T19

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T19.physical_cover_even j)⟩
  · have hi0 : i = 0 := by simpa [residualIndices] using! hi
    subst i
    cases he
    exact Or.inl ⟨ofCharacter original_isPGroup
      BinaryNormalCharacters8T19.N0.physicalCriterion⟩

end T19

namespace T20
open BinaryPairInstalled8T20

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T20.physical_cover_even j)⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [residualIndices] using! hi
    rcases hi01 with rfl | rfl
    · cases he
      exact Or.inl ⟨ofCharacter original_isPGroup
        BinaryNormalCharacters8T20.N0.physicalCriterion⟩
    · cases he
      exact Or.inr ⟨1,BinaryNormalTransport8T20.source_eq,
        BinaryNormalTransport8T20.axis_eq⟩

end T20

namespace T21
open BinaryPairInstalled8T21

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T21.physical_cover_even j)⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [residualIndices] using! hi
    rcases hi01 with rfl | rfl
    · cases he
      exact Or.inl ⟨ofCharacter original_isPGroup
        BinaryNormalCharacters8T21.N0.physicalCriterion⟩
    · cases he
      exact Or.inr ⟨2,BinaryNormalTransport8T21.source_eq,
        BinaryNormalTransport8T21.axis_eq⟩

end T21

namespace T30
open BinaryPairInstalled8T30

theorem orderEntryCoverage (N : Subgroup Original) [N.Normal] :
    OrderFiniteEntry8 Original N := by
  rcases normal_coverage N with ⟨j,rfl⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨ofInstalledPair original_isPGroup frame generators generators_full
      (physicalCertificates j) (physical_width j) (SymmetricSubgroupAsymptotics.BinaryDegreeEightDirectEntryCoverage.T30.physical_cover_even j)⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [residualIndices] using! hi
    rcases hi01 with rfl | rfl
    · cases he
      exact Or.inl ⟨ofCharacter original_isPGroup
        BinaryNormalCharacters8T30.N0.physicalCriterion⟩
    · cases he
      exact Or.inl ⟨ofCharacter original_isPGroup
        BinaryNormalCharacters8T30.N1.physicalCriterion⟩

end T30

/-! ## Aggregation and return to the literal original action -/

/-- The weighted form of `BinaryDegreeEightDirectEntryCoverage.finiteWeightedEntryCoverage`. -/
theorem finiteOrderEntryCoverage (i : Fin 26) (hi : i ∉ baseIndices)
    (N : Subgroup (actions i)) [hN : N.Normal] :
    OrderFiniteEntry8 (actions i) N := by
  fin_cases i
  · exact @T1.orderEntryCoverage N hN
  · exact @T2.orderEntryCoverage N hN
  · exact @T3.orderEntryCoverage N hN
  · exact @T4.orderEntryCoverage N hN
  · exact @T5.orderEntryCoverage N hN
  · exact @T6.orderEntryCoverage N hN
  · exact @T7.orderEntryCoverage N hN
  · exact @T8.orderEntryCoverage N hN
  · exact @T9.orderEntryCoverage N hN
  · exact @T10.orderEntryCoverage N hN
  · exact @T11.orderEntryCoverage N hN
  · exact @T15.orderEntryCoverage N hN
  · exact @T16.orderEntryCoverage N hN
  · exact @T17.orderEntryCoverage N hN
  · exact False.elim (hi (by decide +kernel))
  · exact @T19.orderEntryCoverage N hN
  · exact @T20.orderEntryCoverage N hN
  · exact @T21.orderEntryCoverage N hN
  · exact False.elim (hi (by decide +kernel))
  · exact False.elim (hi (by decide +kernel))
  · exact False.elim (hi (by decide +kernel))
  · exact False.elim (hi (by decide +kernel))
  · exact False.elim (hi (by decide +kernel))
  · exact @T30.orderEntryCoverage N hN
  · exact False.elim (hi (by decide +kernel))
  · exact False.elim (hi (by decide +kernel))

/-- The weighted form of `BinaryDegreeEightDirectEntryCoverage.pullbackConjugateEntry`. -/
def pullbackConjugateEntry
    {U V : Subgroup (Equiv.Perm (Fin 8))}
    {N : Subgroup U} [N.Normal]
    (g : Equiv.Perm (Fin 8)) (hg : MulAut.conj g • U = V)
    (E : OrderEntry8 V (actionConjugacyNormal g hg N)) :
    OrderEntry8 U N := by
  have haxis :
      (actionConjugacyNormal g hg N).map
        (actionConjugacyEquiv g hg).symm.toMonoidHom = N := by
    rw [actionConjugacyNormal,Subgroup.map_map]
    simpa using! Subgroup.map_id N
  exact OrderDirectEntry.transport
    (actionConjugacyEquiv g hg).symm haxis E

/-- The weighted form of
`BinaryDegreeEightDirectEntryCoverage.complete_axis_weighted_or_carrier`. -/
theorem complete_axis_order_or_carrier
    (U : Subgroup (Equiv.Perm (Fin 8))) (hU : IsPGroup 2 U)
    (ht : PermutationSubgroupTransitive U)
    (N : Subgroup U) [N.Normal] :
    Nonempty (OrderEntry8 U N) ∨ CarrierOwner U N := by
  obtain ⟨i,g,hg⟩ := BinaryActionRegistry8.complete U hU ht
  by_cases hi : i ∈ baseIndices
  · obtain ⟨b,hb⟩ := (mem_baseIndices_iff i).mp hi
    subst i
    exact Or.inr (.base b g hg)
  · rcases finiteOrderEntryCoverage i hi
      (actionConjugacyNormal g hg N) with hentry | hcarrier
    · obtain ⟨E⟩ := hentry
      exact Or.inl ⟨pullbackConjugateEntry g hg E⟩
    · obtain ⟨e,hsource,haxis⟩ := hcarrier
      exact Or.inr (.exceptional i g hg e hsource haxis)

end SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderCoverage

end
