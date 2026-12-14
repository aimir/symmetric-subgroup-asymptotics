module

public import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairCertificateCapacity
public import SymmetricSubgroupAsymptotics.Certificates.Pair8.Local8T
public import SymmetricSubgroupAsymptotics.Certificates.Pair8.Local8T30
section

@[expose] public section

/-! Every pair record for 8T1, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T1
local instance : Group BinaryNormal8T1.Source := BinaryMenuCayley8T1.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T1.generators)
abbrev frame := BinaryPair8T1.Frame0.physicalFrame

def generators (j : Fin 1) : Original :=
  BinaryMenuCayley8T1.originalEquiv (BinaryNormal8T1.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T1.originalEquiv.toMonoidHom)
    BinaryNormal8T1.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T1.originalEquiv.toMonoidHom
    BinaryMenuCayley8T1.originalEquiv.surjective
  have he : BinaryMenuCayley8T1.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T1.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T1.source_isPGroup.of_surjective
    BinaryMenuCayley8T1.originalEquiv.toMonoidHom BinaryMenuCayley8T1.originalEquiv.surjective

def pairIndices : Fin 4 → Fin 4 := (Fin.cases (0 : Fin 4) (Fin.cases (1 : Fin 4) (Fin.cases (2 : Fin 4) (Fin.cases (3 : Fin 4) Fin.elim0))))
def residualIndices : List (Fin 4) := []
theorem index_coverage (i : Fin 4) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 4) : Subgroup Original :=
  (BinaryNormal8T1.states (pairIndices j)).kernel.map BinaryMenuCayley8T1.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 4) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T1.originalEquiv.surjective

def physicalCertificates : (j : Fin 4) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T1.N0.certificate.transport BinaryMenuCayley8T1.originalEquiv) (Fin.cases (BinaryPairLocal8T1.N1.certificate.transport BinaryMenuCayley8T1.originalEquiv) (Fin.cases (BinaryPairLocal8T1.N2.certificate.transport BinaryMenuCayley8T1.originalEquiv) (Fin.cases (BinaryPairLocal8T1.N3.certificate.transport BinaryMenuCayley8T1.originalEquiv) (fun i => Fin.elim0 i)))))

theorem physical_width (j : Fin 4) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 4) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 4) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 4) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 4) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 4) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T1.states i).kernel.map
        BinaryMenuCayley8T1.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T1.registry.complete_map_of_equiv
    BinaryNormal8T1.source_isPGroup BinaryMenuCayley8T1.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T1

end
end

end

section

@[expose] public section

/-! Every pair record for 8T2, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T2
local instance : Group BinaryNormal8T2.Source := BinaryMenuCayley8T2.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T2.generators)
abbrev frame := BinaryPair8T2.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T2.originalEquiv (BinaryNormal8T2.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T2.originalEquiv.toMonoidHom)
    BinaryNormal8T2.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T2.originalEquiv.toMonoidHom
    BinaryMenuCayley8T2.originalEquiv.surjective
  have he : BinaryMenuCayley8T2.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T2.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T2.source_isPGroup.of_surjective
    BinaryMenuCayley8T2.originalEquiv.toMonoidHom BinaryMenuCayley8T2.originalEquiv.surjective

def pairIndices : Fin 8 → Fin 8 := (Fin.cases (0 : Fin 8) (Fin.cases (1 : Fin 8) (Fin.cases (2 : Fin 8) (Fin.cases (3 : Fin 8) (Fin.cases (4 : Fin 8) (Fin.cases (5 : Fin 8) (Fin.cases (6 : Fin 8) (Fin.cases (7 : Fin 8) Fin.elim0))))))))
def residualIndices : List (Fin 8) := []
theorem index_coverage (i : Fin 8) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 8) : Subgroup Original :=
  (BinaryNormal8T2.states (pairIndices j)).kernel.map BinaryMenuCayley8T2.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 8) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T2.originalEquiv.surjective

def physicalCertificates : (j : Fin 8) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T2.N0.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N1.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N2.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N3.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N4.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N5.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N6.certificate.transport BinaryMenuCayley8T2.originalEquiv) (Fin.cases (BinaryPairLocal8T2.N7.certificate.transport BinaryMenuCayley8T2.originalEquiv) (fun i => Fin.elim0 i)))))))))

theorem physical_width (j : Fin 8) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 8) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 8) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 8) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 8) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 8) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T2.states i).kernel.map
        BinaryMenuCayley8T2.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T2.registry.complete_map_of_equiv
    BinaryNormal8T2.source_isPGroup BinaryMenuCayley8T2.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T2

end
end

end

section

@[expose] public section

/-! Every pair record for 8T3, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T3
local instance : Group BinaryNormal8T3.Source := BinaryMenuCayley8T3.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T3.generators)
abbrev frame := BinaryPair8T3.Frame0.physicalFrame

def generators (j : Fin 3) : Original :=
  BinaryMenuCayley8T3.originalEquiv (BinaryNormal8T3.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T3.originalEquiv.toMonoidHom)
    BinaryNormal8T3.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T3.originalEquiv.toMonoidHom
    BinaryMenuCayley8T3.originalEquiv.surjective
  have he : BinaryMenuCayley8T3.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T3.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T3.source_isPGroup.of_surjective
    BinaryMenuCayley8T3.originalEquiv.toMonoidHom BinaryMenuCayley8T3.originalEquiv.surjective

def pairIndices : Fin 16 → Fin 16 := (Fin.cases (0 : Fin 16) (Fin.cases (1 : Fin 16) (Fin.cases (2 : Fin 16) (Fin.cases (3 : Fin 16) (Fin.cases (4 : Fin 16) (Fin.cases (5 : Fin 16) (Fin.cases (6 : Fin 16) (Fin.cases (7 : Fin 16) (Fin.cases (8 : Fin 16) (Fin.cases (9 : Fin 16) (Fin.cases (10 : Fin 16) (Fin.cases (11 : Fin 16) (Fin.cases (12 : Fin 16) (Fin.cases (13 : Fin 16) (Fin.cases (14 : Fin 16) (Fin.cases (15 : Fin 16) Fin.elim0))))))))))))))))
def residualIndices : List (Fin 16) := []
theorem index_coverage (i : Fin 16) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 16) : Subgroup Original :=
  (BinaryNormal8T3.states (pairIndices j)).kernel.map BinaryMenuCayley8T3.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 16) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T3.originalEquiv.surjective

def physicalCertificates : (j : Fin 16) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T3.N0.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N1.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N2.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N3.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N4.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N5.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N6.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N7.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N8.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N9.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N10.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N11.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N12.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N13.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N14.certificate.transport BinaryMenuCayley8T3.originalEquiv) (Fin.cases (BinaryPairLocal8T3.N15.certificate.transport BinaryMenuCayley8T3.originalEquiv) (fun i => Fin.elim0 i)))))))))))))))))

theorem physical_width (j : Fin 16) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 16) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 16) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 16) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 16) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 16) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T3.states i).kernel.map
        BinaryMenuCayley8T3.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T3.registry.complete_map_of_equiv
    BinaryNormal8T3.source_isPGroup BinaryMenuCayley8T3.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T3

end
end

end

section

@[expose] public section

/-! Every pair record for 8T4, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T4
local instance : Group BinaryNormal8T4.Source := BinaryMenuCayley8T4.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)
abbrev frame := BinaryPair8T4.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T4.originalEquiv (BinaryNormal8T4.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T4.originalEquiv.toMonoidHom)
    BinaryNormal8T4.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T4.originalEquiv.toMonoidHom
    BinaryMenuCayley8T4.originalEquiv.surjective
  have he : BinaryMenuCayley8T4.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T4.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T4.source_isPGroup.of_surjective
    BinaryMenuCayley8T4.originalEquiv.toMonoidHom BinaryMenuCayley8T4.originalEquiv.surjective

def pairIndices : Fin 6 → Fin 6 := (Fin.cases (0 : Fin 6) (Fin.cases (1 : Fin 6) (Fin.cases (2 : Fin 6) (Fin.cases (3 : Fin 6) (Fin.cases (4 : Fin 6) (Fin.cases (5 : Fin 6) Fin.elim0))))))
def residualIndices : List (Fin 6) := []
theorem index_coverage (i : Fin 6) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 6) : Subgroup Original :=
  (BinaryNormal8T4.states (pairIndices j)).kernel.map BinaryMenuCayley8T4.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 6) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T4.originalEquiv.surjective

def physicalCertificates : (j : Fin 6) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T4.N0.certificate.transport BinaryMenuCayley8T4.originalEquiv) (Fin.cases (BinaryPairLocal8T4.N1.certificate.transport BinaryMenuCayley8T4.originalEquiv) (Fin.cases (BinaryPairLocal8T4.N2.certificate.transport BinaryMenuCayley8T4.originalEquiv) (Fin.cases (BinaryPairLocal8T4.N3.certificate.transport BinaryMenuCayley8T4.originalEquiv) (Fin.cases (BinaryPairLocal8T4.N4.certificate.transport BinaryMenuCayley8T4.originalEquiv) (Fin.cases (BinaryPairLocal8T4.N5.certificate.transport BinaryMenuCayley8T4.originalEquiv) (fun i => Fin.elim0 i)))))))

theorem physical_width (j : Fin 6) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 6) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 6) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 6) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 6) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 6) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T4.states i).kernel.map
        BinaryMenuCayley8T4.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T4.registry.complete_map_of_equiv
    BinaryNormal8T4.source_isPGroup BinaryMenuCayley8T4.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T4

end
end

end

section

@[expose] public section

/-! Every pair record for 8T5, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T5
local instance : Group BinaryNormal8T5.Source := BinaryMenuCayley8T5.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)
abbrev frame := BinaryPair8T5.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T5.originalEquiv (BinaryNormal8T5.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T5.originalEquiv.toMonoidHom)
    BinaryNormal8T5.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T5.originalEquiv.toMonoidHom
    BinaryMenuCayley8T5.originalEquiv.surjective
  have he : BinaryMenuCayley8T5.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T5.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T5.source_isPGroup.of_surjective
    BinaryMenuCayley8T5.originalEquiv.toMonoidHom BinaryMenuCayley8T5.originalEquiv.surjective

def pairIndices : Fin 6 → Fin 6 := (Fin.cases (0 : Fin 6) (Fin.cases (1 : Fin 6) (Fin.cases (2 : Fin 6) (Fin.cases (3 : Fin 6) (Fin.cases (4 : Fin 6) (Fin.cases (5 : Fin 6) Fin.elim0))))))
def residualIndices : List (Fin 6) := []
theorem index_coverage (i : Fin 6) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 6) : Subgroup Original :=
  (BinaryNormal8T5.states (pairIndices j)).kernel.map BinaryMenuCayley8T5.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 6) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T5.originalEquiv.surjective

def physicalCertificates : (j : Fin 6) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T5.N0.certificate.transport BinaryMenuCayley8T5.originalEquiv) (Fin.cases (BinaryPairLocal8T5.N1.certificate.transport BinaryMenuCayley8T5.originalEquiv) (Fin.cases (BinaryPairLocal8T5.N2.certificate.transport BinaryMenuCayley8T5.originalEquiv) (Fin.cases (BinaryPairLocal8T5.N3.certificate.transport BinaryMenuCayley8T5.originalEquiv) (Fin.cases (BinaryPairLocal8T5.N4.certificate.transport BinaryMenuCayley8T5.originalEquiv) (Fin.cases (BinaryPairLocal8T5.N5.certificate.transport BinaryMenuCayley8T5.originalEquiv) (fun i => Fin.elim0 i)))))))

theorem physical_width (j : Fin 6) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 6) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 6) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 6) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 6) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 6) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T5.states i).kernel.map
        BinaryMenuCayley8T5.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T5.registry.complete_map_of_equiv
    BinaryNormal8T5.source_isPGroup BinaryMenuCayley8T5.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T5

end
end

end

section

@[expose] public section

/-! Every pair record for 8T6, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T6
local instance : Group BinaryNormal8T6.Source := BinaryMenuCayley8T6.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T6.generators)
abbrev frame := BinaryPair8T6.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T6.originalEquiv (BinaryNormal8T6.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T6.originalEquiv.toMonoidHom)
    BinaryNormal8T6.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T6.originalEquiv.toMonoidHom
    BinaryMenuCayley8T6.originalEquiv.surjective
  have he : BinaryMenuCayley8T6.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T6.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T6.source_isPGroup.of_surjective
    BinaryMenuCayley8T6.originalEquiv.toMonoidHom BinaryMenuCayley8T6.originalEquiv.surjective

def pairIndices : Fin 7 → Fin 7 := (Fin.cases (0 : Fin 7) (Fin.cases (1 : Fin 7) (Fin.cases (2 : Fin 7) (Fin.cases (3 : Fin 7) (Fin.cases (4 : Fin 7) (Fin.cases (5 : Fin 7) (Fin.cases (6 : Fin 7) Fin.elim0)))))))
def residualIndices : List (Fin 7) := []
theorem index_coverage (i : Fin 7) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 7) : Subgroup Original :=
  (BinaryNormal8T6.states (pairIndices j)).kernel.map BinaryMenuCayley8T6.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 7) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T6.originalEquiv.surjective

def physicalCertificates : (j : Fin 7) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T6.N0.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N1.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N2.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N3.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N4.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N5.certificate.transport BinaryMenuCayley8T6.originalEquiv) (Fin.cases (BinaryPairLocal8T6.N6.certificate.transport BinaryMenuCayley8T6.originalEquiv) (fun i => Fin.elim0 i))))))))

theorem physical_width (j : Fin 7) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 7) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 7) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 7) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 7) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 7) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T6.states i).kernel.map
        BinaryMenuCayley8T6.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T6.registry.complete_map_of_equiv
    BinaryNormal8T6.source_isPGroup BinaryMenuCayley8T6.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T6

end
end

end

section

@[expose] public section

/-! Every pair record for 8T7, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T7
local instance : Group BinaryNormal8T7.Source := BinaryMenuCayley8T7.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T7.generators)
abbrev frame := BinaryPair8T7.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T7.originalEquiv (BinaryNormal8T7.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T7.originalEquiv.toMonoidHom)
    BinaryNormal8T7.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T7.originalEquiv.toMonoidHom
    BinaryMenuCayley8T7.originalEquiv.surjective
  have he : BinaryMenuCayley8T7.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T7.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T7.source_isPGroup.of_surjective
    BinaryMenuCayley8T7.originalEquiv.toMonoidHom BinaryMenuCayley8T7.originalEquiv.surjective

def pairIndices : Fin 8 → Fin 9 := (Fin.cases (1 : Fin 9) (Fin.cases (2 : Fin 9) (Fin.cases (3 : Fin 9) (Fin.cases (4 : Fin 9) (Fin.cases (5 : Fin 9) (Fin.cases (6 : Fin 9) (Fin.cases (7 : Fin 9) (Fin.cases (8 : Fin 9) Fin.elim0))))))))
def residualIndices : List (Fin 9) := [0]
theorem index_coverage (i : Fin 9) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 8) : Subgroup Original :=
  (BinaryNormal8T7.states (pairIndices j)).kernel.map BinaryMenuCayley8T7.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 8) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T7.originalEquiv.surjective

def physicalCertificates : (j : Fin 8) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T7.N1.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N2.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N3.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N4.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N5.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N6.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N7.certificate.transport BinaryMenuCayley8T7.originalEquiv) (Fin.cases (BinaryPairLocal8T7.N8.certificate.transport BinaryMenuCayley8T7.originalEquiv) (fun i => Fin.elim0 i)))))))))

theorem physical_width (j : Fin 8) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 8) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 8) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 8) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 8) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 8) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T7.states i).kernel.map
        BinaryMenuCayley8T7.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T7.registry.complete_map_of_equiv
    BinaryNormal8T7.source_isPGroup BinaryMenuCayley8T7.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T7

end
end

end

section

@[expose] public section

/-! Every pair record for 8T8, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T8
local instance : Group BinaryNormal8T8.Source := BinaryMenuCayley8T8.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T8.generators)
abbrev frame := BinaryPair8T8.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T8.originalEquiv (BinaryNormal8T8.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T8.originalEquiv.toMonoidHom)
    BinaryNormal8T8.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T8.originalEquiv.toMonoidHom
    BinaryMenuCayley8T8.originalEquiv.surjective
  have he : BinaryMenuCayley8T8.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T8.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T8.source_isPGroup.of_surjective
    BinaryMenuCayley8T8.originalEquiv.toMonoidHom BinaryMenuCayley8T8.originalEquiv.surjective

def pairIndices : Fin 7 → Fin 7 := (Fin.cases (0 : Fin 7) (Fin.cases (1 : Fin 7) (Fin.cases (2 : Fin 7) (Fin.cases (3 : Fin 7) (Fin.cases (4 : Fin 7) (Fin.cases (5 : Fin 7) (Fin.cases (6 : Fin 7) Fin.elim0)))))))
def residualIndices : List (Fin 7) := []
theorem index_coverage (i : Fin 7) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 7) : Subgroup Original :=
  (BinaryNormal8T8.states (pairIndices j)).kernel.map BinaryMenuCayley8T8.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 7) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T8.originalEquiv.surjective

def physicalCertificates : (j : Fin 7) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T8.N0.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N1.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N2.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N3.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N4.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N5.certificate.transport BinaryMenuCayley8T8.originalEquiv) (Fin.cases (BinaryPairLocal8T8.N6.certificate.transport BinaryMenuCayley8T8.originalEquiv) (fun i => Fin.elim0 i))))))))

theorem physical_width (j : Fin 7) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 7) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 7) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 7) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 7) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 7) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T8.states i).kernel.map
        BinaryMenuCayley8T8.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T8.registry.complete_map_of_equiv
    BinaryNormal8T8.source_isPGroup BinaryMenuCayley8T8.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T8

end
end

end

section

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

end
end

end

section

@[expose] public section

/-! Every pair record for 8T10, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T10
local instance : Group BinaryNormal8T10.Source := BinaryMenuCayley8T10.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)
abbrev frame := BinaryPair8T10.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T10.originalEquiv (BinaryNormal8T10.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T10.originalEquiv.toMonoidHom)
    BinaryNormal8T10.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T10.originalEquiv.toMonoidHom
    BinaryMenuCayley8T10.originalEquiv.surjective
  have he : BinaryMenuCayley8T10.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T10.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T10.source_isPGroup.of_surjective
    BinaryMenuCayley8T10.originalEquiv.toMonoidHom BinaryMenuCayley8T10.originalEquiv.surjective

def pairIndices : Fin 11 → Fin 11 := (Fin.cases (0 : Fin 11) (Fin.cases (1 : Fin 11) (Fin.cases (2 : Fin 11) (Fin.cases (3 : Fin 11) (Fin.cases (4 : Fin 11) (Fin.cases (5 : Fin 11) (Fin.cases (6 : Fin 11) (Fin.cases (7 : Fin 11) (Fin.cases (8 : Fin 11) (Fin.cases (9 : Fin 11) (Fin.cases (10 : Fin 11) Fin.elim0)))))))))))
def residualIndices : List (Fin 11) := []
theorem index_coverage (i : Fin 11) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 11) : Subgroup Original :=
  (BinaryNormal8T10.states (pairIndices j)).kernel.map BinaryMenuCayley8T10.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 11) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T10.originalEquiv.surjective

def physicalCertificates : (j : Fin 11) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T10.N0.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N1.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N2.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N3.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N4.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N5.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N6.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N7.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N8.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N9.certificate.transport BinaryMenuCayley8T10.originalEquiv) (Fin.cases (BinaryPairLocal8T10.N10.certificate.transport BinaryMenuCayley8T10.originalEquiv) (fun i => Fin.elim0 i))))))))))))

theorem physical_width (j : Fin 11) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 11) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 11) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 11) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T10.states i).kernel.map
        BinaryMenuCayley8T10.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T10.registry.complete_map_of_equiv
    BinaryNormal8T10.source_isPGroup BinaryMenuCayley8T10.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T10

end
end

end

section

@[expose] public section

/-! Every pair record for 8T11, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T11
local instance : Group BinaryNormal8T11.Source := BinaryMenuCayley8T11.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)
abbrev frame := BinaryPair8T11.Frame0.physicalFrame

def generators (j : Fin 3) : Original :=
  BinaryMenuCayley8T11.originalEquiv (BinaryNormal8T11.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T11.originalEquiv.toMonoidHom)
    BinaryNormal8T11.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T11.originalEquiv.toMonoidHom
    BinaryMenuCayley8T11.originalEquiv.surjective
  have he : BinaryMenuCayley8T11.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T11.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T11.source_isPGroup.of_surjective
    BinaryMenuCayley8T11.originalEquiv.toMonoidHom BinaryMenuCayley8T11.originalEquiv.surjective

def pairIndices : Fin 16 → Fin 17 := (Fin.cases (1 : Fin 17) (Fin.cases (2 : Fin 17) (Fin.cases (3 : Fin 17) (Fin.cases (4 : Fin 17) (Fin.cases (5 : Fin 17) (Fin.cases (6 : Fin 17) (Fin.cases (7 : Fin 17) (Fin.cases (8 : Fin 17) (Fin.cases (9 : Fin 17) (Fin.cases (10 : Fin 17) (Fin.cases (11 : Fin 17) (Fin.cases (12 : Fin 17) (Fin.cases (13 : Fin 17) (Fin.cases (14 : Fin 17) (Fin.cases (15 : Fin 17) (Fin.cases (16 : Fin 17) Fin.elim0))))))))))))))))
def residualIndices : List (Fin 17) := [0]
theorem index_coverage (i : Fin 17) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 16) : Subgroup Original :=
  (BinaryNormal8T11.states (pairIndices j)).kernel.map BinaryMenuCayley8T11.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 16) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T11.originalEquiv.surjective

def physicalCertificates : (j : Fin 16) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T11.N1.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N2.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N3.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N4.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N5.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N6.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N7.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N8.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N9.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N10.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N11.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N12.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N13.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N14.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N15.certificate.transport BinaryMenuCayley8T11.originalEquiv) (Fin.cases (BinaryPairLocal8T11.N16.certificate.transport BinaryMenuCayley8T11.originalEquiv) (fun i => Fin.elim0 i)))))))))))))))))

theorem physical_width (j : Fin 16) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 16) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 16) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 16) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 16) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 16) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T11.states i).kernel.map
        BinaryMenuCayley8T11.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T11.registry.complete_map_of_equiv
    BinaryNormal8T11.source_isPGroup BinaryMenuCayley8T11.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T11

end
end

end

section

@[expose] public section

/-! Every pair record for 8T15, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T15
local instance : Group BinaryNormal8T15.Source := BinaryMenuCayley8T15.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T15.generators)
abbrev frame := BinaryPair8T15.Frame0.physicalFrame

def generators (j : Fin 3) : Original :=
  BinaryMenuCayley8T15.originalEquiv (BinaryNormal8T15.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T15.originalEquiv.toMonoidHom)
    BinaryNormal8T15.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T15.originalEquiv.toMonoidHom
    BinaryMenuCayley8T15.originalEquiv.surjective
  have he : BinaryMenuCayley8T15.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T15.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T15.source_isPGroup.of_surjective
    BinaryMenuCayley8T15.originalEquiv.toMonoidHom BinaryMenuCayley8T15.originalEquiv.surjective

def pairIndices : Fin 19 → Fin 20 := (Fin.cases (1 : Fin 20) (Fin.cases (2 : Fin 20) (Fin.cases (3 : Fin 20) (Fin.cases (4 : Fin 20) (Fin.cases (5 : Fin 20) (Fin.cases (6 : Fin 20) (Fin.cases (7 : Fin 20) (Fin.cases (8 : Fin 20) (Fin.cases (9 : Fin 20) (Fin.cases (10 : Fin 20) (Fin.cases (11 : Fin 20) (Fin.cases (12 : Fin 20) (Fin.cases (13 : Fin 20) (Fin.cases (14 : Fin 20) (Fin.cases (15 : Fin 20) (Fin.cases (16 : Fin 20) (Fin.cases (17 : Fin 20) (Fin.cases (18 : Fin 20) (Fin.cases (19 : Fin 20) Fin.elim0)))))))))))))))))))
def residualIndices : List (Fin 20) := [0]
theorem index_coverage (i : Fin 20) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 19) : Subgroup Original :=
  (BinaryNormal8T15.states (pairIndices j)).kernel.map BinaryMenuCayley8T15.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 19) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T15.originalEquiv.surjective

def physicalCertificates : (j : Fin 19) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T15.N1.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N2.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N3.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N4.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N5.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N6.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N7.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N8.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N9.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N10.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N11.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N12.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N13.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N14.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N15.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N16.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N17.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N18.certificate.transport BinaryMenuCayley8T15.originalEquiv) (Fin.cases (BinaryPairLocal8T15.N19.certificate.transport BinaryMenuCayley8T15.originalEquiv) (fun i => Fin.elim0 i))))))))))))))))))))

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
      ∃ i∈residualIndices, (BinaryNormal8T15.states i).kernel.map
        BinaryMenuCayley8T15.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T15.registry.complete_map_of_equiv
    BinaryNormal8T15.source_isPGroup BinaryMenuCayley8T15.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T15

end
end

end

section

@[expose] public section

/-! Every pair record for 8T16, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T16
local instance : Group BinaryNormal8T16.Source := BinaryMenuCayley8T16.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T16.generators)
abbrev frame := BinaryPair8T16.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T16.originalEquiv (BinaryNormal8T16.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T16.originalEquiv.toMonoidHom)
    BinaryNormal8T16.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T16.originalEquiv.toMonoidHom
    BinaryMenuCayley8T16.originalEquiv.surjective
  have he : BinaryMenuCayley8T16.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T16.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T16.source_isPGroup.of_surjective
    BinaryMenuCayley8T16.originalEquiv.toMonoidHom BinaryMenuCayley8T16.originalEquiv.surjective

def pairIndices : Fin 10 → Fin 12 := (Fin.cases (2 : Fin 12) (Fin.cases (3 : Fin 12) (Fin.cases (4 : Fin 12) (Fin.cases (5 : Fin 12) (Fin.cases (6 : Fin 12) (Fin.cases (7 : Fin 12) (Fin.cases (8 : Fin 12) (Fin.cases (9 : Fin 12) (Fin.cases (10 : Fin 12) (Fin.cases (11 : Fin 12) Fin.elim0))))))))))
def residualIndices : List (Fin 12) := [0,1]
theorem index_coverage (i : Fin 12) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 10) : Subgroup Original :=
  (BinaryNormal8T16.states (pairIndices j)).kernel.map BinaryMenuCayley8T16.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 10) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T16.originalEquiv.surjective

def physicalCertificates : (j : Fin 10) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T16.N2.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N3.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N4.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N5.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N6.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N7.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N8.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N9.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N10.certificate.transport BinaryMenuCayley8T16.originalEquiv) (Fin.cases (BinaryPairLocal8T16.N11.certificate.transport BinaryMenuCayley8T16.originalEquiv) (fun i => Fin.elim0 i)))))))))))

theorem physical_width (j : Fin 10) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 10) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 10) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 10) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T16.states i).kernel.map
        BinaryMenuCayley8T16.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T16.registry.complete_map_of_equiv
    BinaryNormal8T16.source_isPGroup BinaryMenuCayley8T16.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T16

end
end

end

section

@[expose] public section

/-! Every pair record for 8T17, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T17
local instance : Group BinaryNormal8T17.Source := BinaryMenuCayley8T17.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T17.generators)
abbrev frame := BinaryPair8T17.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T17.originalEquiv (BinaryNormal8T17.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T17.originalEquiv.toMonoidHom)
    BinaryNormal8T17.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T17.originalEquiv.toMonoidHom
    BinaryMenuCayley8T17.originalEquiv.surjective
  have he : BinaryMenuCayley8T17.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T17.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T17.source_isPGroup.of_surjective
    BinaryMenuCayley8T17.originalEquiv.toMonoidHom BinaryMenuCayley8T17.originalEquiv.surjective

def pairIndices : Fin 11 → Fin 12 := (Fin.cases (1 : Fin 12) (Fin.cases (2 : Fin 12) (Fin.cases (3 : Fin 12) (Fin.cases (4 : Fin 12) (Fin.cases (5 : Fin 12) (Fin.cases (6 : Fin 12) (Fin.cases (7 : Fin 12) (Fin.cases (8 : Fin 12) (Fin.cases (9 : Fin 12) (Fin.cases (10 : Fin 12) (Fin.cases (11 : Fin 12) Fin.elim0)))))))))))
def residualIndices : List (Fin 12) := [0]
theorem index_coverage (i : Fin 12) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 11) : Subgroup Original :=
  (BinaryNormal8T17.states (pairIndices j)).kernel.map BinaryMenuCayley8T17.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 11) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T17.originalEquiv.surjective

def physicalCertificates : (j : Fin 11) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T17.N1.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N2.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N3.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N4.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N5.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N6.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N7.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N8.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N9.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N10.certificate.transport BinaryMenuCayley8T17.originalEquiv) (Fin.cases (BinaryPairLocal8T17.N11.certificate.transport BinaryMenuCayley8T17.originalEquiv) (fun i => Fin.elim0 i))))))))))))

theorem physical_width (j : Fin 11) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 11) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 11) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 11) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T17.states i).kernel.map
        BinaryMenuCayley8T17.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T17.registry.complete_map_of_equiv
    BinaryNormal8T17.source_isPGroup BinaryMenuCayley8T17.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T17

end
end

end

section

@[expose] public section

/-! Every pair record for 8T19, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T19
local instance : Group BinaryNormal8T19.Source := BinaryMenuCayley8T19.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T19.generators)
abbrev frame := BinaryPair8T19.Frame0.physicalFrame

def generators (j : Fin 4) : Original :=
  BinaryMenuCayley8T19.originalEquiv (BinaryNormal8T19.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T19.originalEquiv.toMonoidHom)
    BinaryNormal8T19.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T19.originalEquiv.toMonoidHom
    BinaryMenuCayley8T19.originalEquiv.surjective
  have he : BinaryMenuCayley8T19.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T19.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T19.source_isPGroup.of_surjective
    BinaryMenuCayley8T19.originalEquiv.toMonoidHom BinaryMenuCayley8T19.originalEquiv.surjective

def pairIndices : Fin 11 → Fin 12 := (Fin.cases (1 : Fin 12) (Fin.cases (2 : Fin 12) (Fin.cases (3 : Fin 12) (Fin.cases (4 : Fin 12) (Fin.cases (5 : Fin 12) (Fin.cases (6 : Fin 12) (Fin.cases (7 : Fin 12) (Fin.cases (8 : Fin 12) (Fin.cases (9 : Fin 12) (Fin.cases (10 : Fin 12) (Fin.cases (11 : Fin 12) Fin.elim0)))))))))))
def residualIndices : List (Fin 12) := [0]
theorem index_coverage (i : Fin 12) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 11) : Subgroup Original :=
  (BinaryNormal8T19.states (pairIndices j)).kernel.map BinaryMenuCayley8T19.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 11) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T19.originalEquiv.surjective

def physicalCertificates : (j : Fin 11) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T19.N1.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N2.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N3.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N4.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N5.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N6.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N7.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N8.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N9.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N10.certificate.transport BinaryMenuCayley8T19.originalEquiv) (Fin.cases (BinaryPairLocal8T19.N11.certificate.transport BinaryMenuCayley8T19.originalEquiv) (fun i => Fin.elim0 i))))))))))))

theorem physical_width (j : Fin 11) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 11) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 11) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 11) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T19.states i).kernel.map
        BinaryMenuCayley8T19.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T19.registry.complete_map_of_equiv
    BinaryNormal8T19.source_isPGroup BinaryMenuCayley8T19.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T19

end
end

end

section

@[expose] public section

/-! Every pair record for 8T20, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T20
local instance : Group BinaryNormal8T20.Source := BinaryMenuCayley8T20.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T20.generators)
abbrev frame := BinaryPair8T20.Frame0.physicalFrame

def generators (j : Fin 2) : Original :=
  BinaryMenuCayley8T20.originalEquiv (BinaryNormal8T20.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T20.originalEquiv.toMonoidHom)
    BinaryNormal8T20.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T20.originalEquiv.toMonoidHom
    BinaryMenuCayley8T20.originalEquiv.surjective
  have he : BinaryMenuCayley8T20.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T20.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T20.source_isPGroup.of_surjective
    BinaryMenuCayley8T20.originalEquiv.toMonoidHom BinaryMenuCayley8T20.originalEquiv.surjective

def pairIndices : Fin 10 → Fin 12 := (Fin.cases (2 : Fin 12) (Fin.cases (3 : Fin 12) (Fin.cases (4 : Fin 12) (Fin.cases (5 : Fin 12) (Fin.cases (6 : Fin 12) (Fin.cases (7 : Fin 12) (Fin.cases (8 : Fin 12) (Fin.cases (9 : Fin 12) (Fin.cases (10 : Fin 12) (Fin.cases (11 : Fin 12) Fin.elim0))))))))))
def residualIndices : List (Fin 12) := [0,1]
theorem index_coverage (i : Fin 12) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 10) : Subgroup Original :=
  (BinaryNormal8T20.states (pairIndices j)).kernel.map BinaryMenuCayley8T20.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 10) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T20.originalEquiv.surjective

def physicalCertificates : (j : Fin 10) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T20.N2.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N3.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N4.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N5.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N6.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N7.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N8.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N9.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N10.certificate.transport BinaryMenuCayley8T20.originalEquiv) (Fin.cases (BinaryPairLocal8T20.N11.certificate.transport BinaryMenuCayley8T20.originalEquiv) (fun i => Fin.elim0 i)))))))))))

theorem physical_width (j : Fin 10) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 10) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 10) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 10) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T20.states i).kernel.map
        BinaryMenuCayley8T20.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T20.registry.complete_map_of_equiv
    BinaryNormal8T20.source_isPGroup BinaryMenuCayley8T20.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T20

end
end

end

section

@[expose] public section

/-! Every pair record for 8T21, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T21
local instance : Group BinaryNormal8T21.Source := BinaryMenuCayley8T21.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T21.generators)
abbrev frame := BinaryPair8T21.Frame0.physicalFrame

def generators (j : Fin 3) : Original :=
  BinaryMenuCayley8T21.originalEquiv (BinaryNormal8T21.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T21.originalEquiv.toMonoidHom)
    BinaryNormal8T21.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T21.originalEquiv.toMonoidHom
    BinaryMenuCayley8T21.originalEquiv.surjective
  have he : BinaryMenuCayley8T21.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T21.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T21.source_isPGroup.of_surjective
    BinaryMenuCayley8T21.originalEquiv.toMonoidHom BinaryMenuCayley8T21.originalEquiv.surjective

def pairIndices : Fin 10 → Fin 12 := (Fin.cases (2 : Fin 12) (Fin.cases (3 : Fin 12) (Fin.cases (4 : Fin 12) (Fin.cases (5 : Fin 12) (Fin.cases (6 : Fin 12) (Fin.cases (7 : Fin 12) (Fin.cases (8 : Fin 12) (Fin.cases (9 : Fin 12) (Fin.cases (10 : Fin 12) (Fin.cases (11 : Fin 12) Fin.elim0))))))))))
def residualIndices : List (Fin 12) := [0,1]
theorem index_coverage (i : Fin 12) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 10) : Subgroup Original :=
  (BinaryNormal8T21.states (pairIndices j)).kernel.map BinaryMenuCayley8T21.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 10) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T21.originalEquiv.surjective

def physicalCertificates : (j : Fin 10) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T21.N2.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N3.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N4.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N5.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N6.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N7.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N8.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N9.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N10.certificate.transport BinaryMenuCayley8T21.originalEquiv) (Fin.cases (BinaryPairLocal8T21.N11.certificate.transport BinaryMenuCayley8T21.originalEquiv) (fun i => Fin.elim0 i)))))))))))

theorem physical_width (j : Fin 10) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 10) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 10) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 10) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 10) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T21.states i).kernel.map
        BinaryMenuCayley8T21.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T21.registry.complete_map_of_equiv
    BinaryNormal8T21.source_isPGroup BinaryMenuCayley8T21.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T21

end
end

end

section

@[expose] public section

/-! Every pair record for 8T30, installed on the literal original
permutation subgroup with its retained original normal and physical width.
The residual character/transport indices remain an explicit branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryPairInstalled8T30
local instance : Group BinaryNormal8T30.Source := BinaryMenuCayley8T30.group
abbrev Original := Subgroup.closure (Set.range BinaryMenuCayley8T30.generators)
abbrev frame := BinaryPair8T30.Frame0.physicalFrame

def generators (j : Fin 3) : Original :=
  BinaryMenuCayley8T30.originalEquiv (BinaryNormal8T30.generators j)
theorem generators_full : Subgroup.closure (Set.range generators)=⊤ := by
  have h := congrArg (Subgroup.map BinaryMenuCayley8T30.originalEquiv.toMonoidHom)
    BinaryNormal8T30.generators_full
  rw [MonoidHom.map_closure] at h
  have ht := Subgroup.map_top_of_surjective BinaryMenuCayley8T30.originalEquiv.toMonoidHom
    BinaryMenuCayley8T30.originalEquiv.surjective
  have he : BinaryMenuCayley8T30.originalEquiv.toMonoidHom '' Set.range BinaryNormal8T30.generators=
      Set.range generators := by ext x; simp [generators]
  rw [he] at h
  exact h.trans ht
theorem original_isPGroup : IsPGroup 2 Original :=
  BinaryNormal8T30.source_isPGroup.of_surjective
    BinaryMenuCayley8T30.originalEquiv.toMonoidHom BinaryMenuCayley8T30.originalEquiv.surjective

def pairIndices : Fin 11 → Fin 13 := (Fin.cases (2 : Fin 13) (Fin.cases (3 : Fin 13) (Fin.cases (4 : Fin 13) (Fin.cases (5 : Fin 13) (Fin.cases (6 : Fin 13) (Fin.cases (7 : Fin 13) (Fin.cases (8 : Fin 13) (Fin.cases (9 : Fin 13) (Fin.cases (10 : Fin 13) (Fin.cases (11 : Fin 13) (Fin.cases (12 : Fin 13) Fin.elim0)))))))))))
def residualIndices : List (Fin 13) := [0,1]
theorem index_coverage (i : Fin 13) :
    i∈residualIndices ∨ ∃ j, pairIndices j=i := by revert i; decide +kernel

def physicalNormal (j : Fin 11) : Subgroup Original :=
  (BinaryNormal8T30.states (pairIndices j)).kernel.map BinaryMenuCayley8T30.originalEquiv.toMonoidHom
instance physicalNormal_normal (j : Fin 11) : (physicalNormal j).Normal :=
  Subgroup.Normal.map inferInstance _ BinaryMenuCayley8T30.originalEquiv.surjective

def physicalCertificates : (j : Fin 11) →
    BinaryPairLocalCertificate generators frame.top (physicalNormal j) :=
  (Fin.cases (BinaryPairLocal8T30.N2.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N3.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N4.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N5.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N6.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N7.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N8.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N9.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N10.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N11.certificate.transport BinaryMenuCayley8T30.originalEquiv) (Fin.cases (BinaryPairLocal8T30.N12.certificate.transport BinaryMenuCayley8T30.originalEquiv) (fun i => Fin.elim0 i))))))))))))

theorem physical_width (j : Fin 11) :
    (physicalCertificates j).width=Nat.card (Fin 8) := by
  rw [Nat.card_fin]
  fin_cases j <;> rfl

def physicalCut (j : Fin 11) := sectionSubgroupImage (p := 2)
  (V := frame.kernelSpace ⧸ frame.normalSpace (physicalNormal j))
  (frame.sectionMap (physicalNormal j)) ((physicalCertificates j).kernelCut frame)

theorem physical_cutDimension (j : Fin 11) :
    Module.finrank (ZMod 2) (physicalCut j)=(physicalCertificates j).cutDimension :=
  (physicalCertificates j).cutDimension_eq frame (physicalNormal j)

/-- The exact capacity is for the retained original quotient action after
its retained actual central cut. -/
theorem physical_capacity (j : Fin 11) :
    representationSchurCapacity ((physicalCertificates j).physicalRepresentation
      frame (physicalNormal j) generators generators_full)=
        ((physicalCertificates j).fixedDimension:ℝ) :=
  (physicalCertificates j).capacity_eq frame (physicalNormal j) generators
    generators_full original_isPGroup

/-- The numerical gap is now tied to the actual eight physical points. -/
theorem physical_gap (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*(physicalCertificates j).cutDimension+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  have h := (physicalCertificates j).physical_gap frame (physicalNormal j) generators
    generators_full original_isPGroup (physical_width j)
  simpa only [Nat.card_fin] using! h

theorem physical_gap_actual (j : Fin 11) :
    ((physicalCertificates j).coverDegree:ℝ)+2*Module.finrank (ZMod 2) (physicalCut j)+
      4*representationSchurCapacity ((physicalCertificates j).physicalRepresentation
        frame (physicalNormal j) generators generators_full)<8 := by
  rw [physical_cutDimension]
  exact physical_gap j

/-- Every original normal enters a fully installed pair certificate or one
of the explicitly retained character/transport normal rows. -/
theorem normal_coverage (N : Subgroup Original) [N.Normal] :
    (∃ j, physicalNormal j=N) ∨
      ∃ i∈residualIndices, (BinaryNormal8T30.states i).kernel.map
        BinaryMenuCayley8T30.originalEquiv.toMonoidHom=N := by
  obtain ⟨i,hi⟩ := BinaryNormal8T30.registry.complete_map_of_equiv
    BinaryNormal8T30.source_isPGroup BinaryMenuCayley8T30.originalEquiv N
  rcases index_coverage i with hr|⟨j,hj⟩
  · exact Or.inr ⟨i,hr,hi⟩
  · exact Or.inl ⟨j,by simpa only [physicalNormal,hj] using! hi⟩
end SymmetricSubgroupAsymptotics.BinaryPairInstalled8T30

end
end

end
