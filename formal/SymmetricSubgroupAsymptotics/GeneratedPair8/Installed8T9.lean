module

public import SymmetricSubgroupAsymptotics.BinaryPairCertificateCapacity
public import SymmetricSubgroupAsymptotics.GeneratedPair8.Local8T9

@[expose] public section

/-! Every pair record for 8T9, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T9
local instance : Group BinaryNormal8T9.Source := BinaryMenuCayley8T9.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)
abbrev frame := BinaryPair8T9.Frame0.physicalFrame

def generators (j : Fin 4) : Original :=
  BinaryMenuCayley8T9.originalEquiv (BinaryNormal8T9.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T9.originalEquiv.toMonoidHom)
    BinaryNormal8T9.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T9.originalEquiv.toMonoidHom
    BinaryMenuCayley8T9.originalEquiv.surjective
  have he : BinaryMenuCayley8T9.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T9.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T9.source_isPGroup.of_surjective
    BinaryMenuCayley8T9.originalEquiv.toMonoidHom BinaryMenuCayley8T9.originalEquiv.surjective

def pairIndices : Fin 19 → Fin 19 := (Fin.cases (0 : Fin 19) (Fin.cases (1 : Fin 19) (Fin.cases (2 : Fin 19) (Fin.cases (3 : Fin 19) (Fin.cases (4 : Fin 19) (Fin.cases (5 : Fin 19) (Fin.cases (6 : Fin 19) (Fin.cases (7 : Fin 19) (Fin.cases (8 : Fin 19) (Fin.cases (9 : Fin 19) (Fin.cases (10 : Fin 19) (Fin.cases (11 : Fin 19) (Fin.cases (12 : Fin 19) (Fin.cases (13 : Fin 19) (Fin.cases (14 : Fin 19) (Fin.cases (15 : Fin 19) (Fin.cases (16 : Fin 19) (Fin.cases (17 : Fin 19) (Fin.cases (18 : Fin 19) Fin.elim0)))))))))))))))))))
def residualIndices : List (Fin 19) := []
theorem index_coverage (i : Fin 19) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 19) : Subgroup Original :=
  (BinaryNormal8T9.states (pairIndices j)).kernel.map BinaryMenuCayley8T9.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 19) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T9.originalEquiv.surjective

def physicalCertificates : (j : Fin 19) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T9.N0.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N1.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N2.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N3.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N4.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N5.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N6.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N7.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N8.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N9.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N10.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N11.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N12.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N13.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N14.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N15.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N16.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N17.certificate.transport BinaryMenuCayley8T9.originalEquiv) (Fin.cases (BinaryPairLocal8T9.N18.certificate.transport BinaryMenuCayley8T9.originalEquiv) (fun i => Fin.elim0 i))))))))))))))))))))

theorem physical_width (j : Fin 19) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 19) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 19) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 19) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 19) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 19) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T9.states i).kernel.map
        BinaryMenuCayley8T9.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T9.registry.complete_map_of_equiv
    BinaryNormal8T9.source_isPGroup BinaryMenuCayley8T9.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T9
