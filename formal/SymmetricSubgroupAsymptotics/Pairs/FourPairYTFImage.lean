import SymmetricSubgroupAsymptotics.Pairs.FourPairY2GraphPilot
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallAdditiveTF
import SymmetricSubgroupAsymptotics.Pairs.FourPairYCentralGraph
section

/-! Exact recognition of the selected Y2 central quotient as the existing
TF Xc group. The original graph target generators and sixteen base vectors
are matched on the original eight coordinates; no normal census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY2TFImage
open FourPairY2GraphPilot TwoFourDiagonal NaturalS4 SemidirectProduct

def naturalEight : W4 →* Equiv.Perm (Fin 8) :=
  (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).permCongrHom.toMonoidHom.comp natural

theorem naturalEight_injective : Function.Injective naturalEight :=
  (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).permCongrHom.injective.comp natural_injective

def generatorLift : Fin 6 → W4 :=
  ![inl (c2,c2) * gS, inl (c1,c1) * gS, gS,
    inl (c3,c3) * gS,
    inl (Equiv.swap 0 3 * Equiv.swap 3 2, Equiv.swap 0 1 * Equiv.swap 1 3),
    inl (c1,c2)]

private theorem lift_pair_checked : ∀ (j : Fin 6) (i : Fin 3),
    pairFun (generatorLift j).left.1 i = pairFun (generatorLift j).left.2 i := by
  decide +kernel
private theorem lift_even_checked : ∀ j : Fin 6,
    (generatorLift j).left.1 ∈ a4Set := by
  decide +kernel
private theorem generator_points_checked : ∀ (j : Fin 6) (x : Fin 8),
    naturalEight (generatorLift j) x = targetGenerators j x := by
  decide +kernel

theorem generatorLift_mem (j : Fin 6) : generatorLift j ∈ Xc :=
  ⟨(pairing_eq_iff _ _).mpr (funext (lift_pair_checked j)), lift_even_checked j⟩

def localKlein : Fin 4 → Equiv.Perm (Fin 4) := ![1,c1,c2,c3]

def baseIndex : Fin 4 → Fin 4 → Fin 192 :=
  ![![160,5,51,118], ![3,166,112,53], ![54,115,165,0], ![117,48,6,163]]

private theorem base_points_checked : ∀ (i j : Fin 4) (x : Fin 8),
    naturalEight (inl (localKlein i,localKlein j)) x = targetState (baseIndex i j) x := by
  decide +kernel
private theorem a_points_checked : ∀ x : Fin 8,
    naturalEight gA x = targetState 13 x := by
  decide +kernel
private theorem s_points_checked : ∀ x : Fin 8,
    naturalEight gS x = targetState 164 x := by
  decide +kernel

private theorem targetState_mem (i : Fin 192) : targetState i ∈ Image := by
  have h := certificate.hom_sourceElement i
  change (projection (certificate.sourceElement i) : Equiv.Perm (Fin 8)) = targetState i at h
  rw [← h]
  exact (projection (certificate.sourceElement i)).property

private theorem localKlein_cases (p : Equiv.Perm (Fin 4)) (hp : p ∈ kleinSet) :
    ∃ i : Fin 4, p = localKlein i := by
  rcases kleinSet_cases hp with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

/-- Equality of the actual original target subgroup and the existing TF
natural action range, proved by the two finite generator inclusions. -/
theorem image_eq_range : Image = (naturalEight.comp Xc.subtype).range := by
  apply le_antisymm
  · change Subgroup.closure (Set.range targetGenerators) ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨generatorLift j,generatorLift_mem j⟩,
      Equiv.ext (generator_points_checked j)⟩
  · have hX : Xc ≤ Image.comap naturalEight := by
      rw [Xc_eq_closure]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hb | hg
      · obtain ⟨i,hi⟩ := localKlein_cases x.left.1 hb.2.1
        obtain ⟨j,hj⟩ := localKlein_cases x.left.2 hb.2.2
        have he : x = inl (localKlein i,localKlein j) :=
          (eq_inl_of_right x hb.1).trans (congrArg inl (Prod.ext hi hj))
        change naturalEight x ∈ Image
        rw [he, show naturalEight (inl (localKlein i,localKlein j)) =
          targetState (baseIndex i j) from Equiv.ext (base_points_checked i j)]
        exact targetState_mem _
      · rcases Set.mem_insert_iff.mp hg with h | h
        · subst x
          change naturalEight gA ∈ Image
          rw [show naturalEight gA = targetState 13 from Equiv.ext a_points_checked]
          exact targetState_mem _
        · have hx : x = gS := Set.mem_singleton_iff.mp h
          subst x
          change naturalEight gS ∈ Image
          rw [show naturalEight gS = targetState 164 from Equiv.ext s_points_checked]
          exact targetState_mem _
    rintro _ ⟨x,rfl⟩
    exact hX x.property

def toImage : Xc →* Image :=
  (naturalEight.comp Xc.subtype).codRestrict Image (by
    intro x
    rw [image_eq_range]
    exact ⟨x,rfl⟩)

theorem toImage_bijective : Function.Bijective toImage := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply naturalEight_injective
    exact congrArg Subtype.val h
  · intro y
    have hm : (y : Equiv.Perm (Fin 8)) ∈ (naturalEight.comp Xc.subtype).range :=
      image_eq_range ▸ y.property
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,Subtype.ext hx⟩

/-- Actual recognition, not a replacement of the original Y2 action by a
historical TF action-class label. -/
def imageEquiv : Image ≃* Xc := (MulEquiv.ofBijective toImage toImage_bijective).symm

end SymmetricSubgroupAsymptotics.FourPairY2TFImage

end

end

section

/-! Exact recognition of the selected Y3 central quotient as the existing
TF Xg group. The original graph target generators and sixteen base vectors
are matched on the original eight coordinates; no normal census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY3TFImage
open FourPairY3CentralGraph TwoFourDiagonal NaturalS4 SemidirectProduct

open FourPairY2TFImage

def generatorLift : Fin 5 → W4 :=
  ![inl (c3,c2), inl (c2,c1), inl (c3,c2), inl (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * gS, inl (Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2) * gS]

private theorem lift_pair_checked : ∀ (j : Fin 5) (i : Fin 3),
    pairFun (generatorLift j).left.1 i = pairFun (generatorLift j).left.2 i := by
  decide +kernel
private theorem lift_parity_checked : ∀ j : Fin 5,
    (generatorLift j).left.1 ∈ a4Set ↔ (generatorLift j).right = 1 := by
  decide +kernel
private theorem generator_points_checked : ∀ (j : Fin 5) (x : Fin 8),
    naturalEight (generatorLift j) x = targetGenerators j x := by
  decide +kernel

theorem generatorLift_mem (j : Fin 5) : generatorLift j ∈ Xg :=
  ⟨(pairing_eq_iff _ _).mpr (funext (lift_pair_checked j)), lift_parity_checked j⟩

def baseIndex : Fin 4 → Fin 4 → Fin 192 :=
  ![![162,1,116,55],![51,112,5,166],![4,167,50,113],![117,54,163,0]]

private theorem base_points_checked : ∀ (i j : Fin 4) (x : Fin 8),
    naturalEight (inl (localKlein i,localKlein j)) x = targetState (baseIndex i j) x := by
  decide +kernel
private theorem a_points_checked : ∀ x : Fin 8,
    naturalEight (gA) x = targetState 147 x := by
  decide +kernel
private theorem s_points_checked : ∀ x : Fin 8,
    naturalEight (gT*gS) x = targetState 161 x := by
  decide +kernel

private theorem targetState_mem (i : Fin 192) : targetState i ∈ Image := by
  have h := certificate.hom_sourceElement i
  change (projection (certificate.sourceElement i) : Equiv.Perm (Fin 8)) = targetState i at h
  rw [← h]
  exact (projection (certificate.sourceElement i)).property

private theorem localKlein_cases (p : Equiv.Perm (Fin 4)) (hp : p ∈ kleinSet) :
    ∃ i : Fin 4, p = localKlein i := by
  rcases kleinSet_cases hp with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

/-- Equality of the actual original target subgroup and the existing TF
natural action range, proved by the two finite generator inclusions. -/
theorem image_eq_range : Image = (naturalEight.comp Xg.subtype).range := by
  apply le_antisymm
  · change Subgroup.closure (Set.range targetGenerators) ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨generatorLift j,generatorLift_mem j⟩,
      Equiv.ext (generator_points_checked j)⟩
  · have hX : Xg ≤ Image.comap naturalEight := by
      rw [Xg_eq_closure]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hb | hg
      · obtain ⟨i,hi⟩ := localKlein_cases x.left.1 hb.2.1
        obtain ⟨j,hj⟩ := localKlein_cases x.left.2 hb.2.2
        have he : x = inl (localKlein i,localKlein j) :=
          (eq_inl_of_right x hb.1).trans (congrArg inl (Prod.ext hi hj))
        change naturalEight x ∈ Image
        rw [he, show naturalEight (inl (localKlein i,localKlein j)) =
          targetState (baseIndex i j) from Equiv.ext (base_points_checked i j)]
        exact targetState_mem _
      · rcases Set.mem_insert_iff.mp hg with h | h
        · subst x
          change naturalEight (gA) ∈ Image
          rw [show naturalEight (gA) = targetState 147 from Equiv.ext a_points_checked]
          exact targetState_mem _
        · have hx : x = gT*gS := Set.mem_singleton_iff.mp h
          subst x
          change naturalEight (gT*gS) ∈ Image
          rw [show naturalEight (gT*gS) = targetState 161 from Equiv.ext s_points_checked]
          exact targetState_mem _
    rintro _ ⟨x,rfl⟩
    exact hX x.property

def toImage : Xg →* Image :=
  (naturalEight.comp Xg.subtype).codRestrict Image (by
    intro x
    rw [image_eq_range]
    exact ⟨x,rfl⟩)

theorem toImage_bijective : Function.Bijective toImage := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply naturalEight_injective
    exact congrArg Subtype.val h
  · intro y
    have hm : (y : Equiv.Perm (Fin 8)) ∈ (naturalEight.comp Xg.subtype).range :=
      image_eq_range ▸ y.property
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,Subtype.ext hx⟩

/-- Actual recognition, not a replacement of the original Y3 action by a
historical TF action-class label. -/
def imageEquiv : Image ≃* Xg := (MulEquiv.ofBijective toImage toImage_bijective).symm

end SymmetricSubgroupAsymptotics.FourPairY3TFImage

end

end

section

/-! Exact recognition of the selected Y4 central quotient as the existing
TF Xg group. The original graph target generators and sixteen base vectors
are matched on the original eight coordinates; no normal census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY4TFImage
open FourPairY4CentralGraph TwoFourDiagonal NaturalS4 SemidirectProduct

open FourPairY2TFImage

def generatorLift : Fin 5 → W4 :=
  ![inl (c3,c1), inl (c1,c2), inl (c3,c1), inl (Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2, Equiv.swap 2 3) * gS, inl (Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * gS]

private theorem lift_pair_checked : ∀ (j : Fin 5) (i : Fin 3),
    pairFun (generatorLift j).left.1 i = pairFun (generatorLift j).left.2 i := by
  decide +kernel
private theorem lift_parity_checked : ∀ j : Fin 5,
    (generatorLift j).left.1 ∈ a4Set ↔ (generatorLift j).right = 1 := by
  decide +kernel
private theorem generator_points_checked : ∀ (j : Fin 5) (x : Fin 8),
    naturalEight (generatorLift j) x = targetGenerators j x := by
  decide +kernel

theorem generatorLift_mem (j : Fin 5) : generatorLift j ∈ Xg :=
  ⟨(pairing_eq_iff _ _).mpr (funext (lift_pair_checked j)), lift_parity_checked j⟩

def baseIndex : Fin 4 → Fin 4 → Fin 192 :=
  ![![162,112,0,50],![5,55,167,117],![54,4,116,166],![113,163,51,1]]

private theorem base_points_checked : ∀ (i j : Fin 4) (x : Fin 8),
    naturalEight (inl (localKlein i,localKlein j)) x = targetState (baseIndex i j) x := by
  decide +kernel
private theorem a_points_checked : ∀ x : Fin 8,
    naturalEight (gA) x = targetState 96 x := by
  decide +kernel
private theorem s_points_checked : ∀ x : Fin 8,
    naturalEight (gT*gS) x = targetState 145 x := by
  decide +kernel

private theorem targetState_mem (i : Fin 192) : targetState i ∈ Image := by
  have h := certificate.hom_sourceElement i
  change (projection (certificate.sourceElement i) : Equiv.Perm (Fin 8)) = targetState i at h
  rw [← h]
  exact (projection (certificate.sourceElement i)).property

private theorem localKlein_cases (p : Equiv.Perm (Fin 4)) (hp : p ∈ kleinSet) :
    ∃ i : Fin 4, p = localKlein i := by
  rcases kleinSet_cases hp with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

/-- Equality of the actual original target subgroup and the existing TF
natural action range, proved by the two finite generator inclusions. -/
theorem image_eq_range : Image = (naturalEight.comp Xg.subtype).range := by
  apply le_antisymm
  · change Subgroup.closure (Set.range targetGenerators) ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨generatorLift j,generatorLift_mem j⟩,
      Equiv.ext (generator_points_checked j)⟩
  · have hX : Xg ≤ Image.comap naturalEight := by
      rw [Xg_eq_closure]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hb | hg
      · obtain ⟨i,hi⟩ := localKlein_cases x.left.1 hb.2.1
        obtain ⟨j,hj⟩ := localKlein_cases x.left.2 hb.2.2
        have he : x = inl (localKlein i,localKlein j) :=
          (eq_inl_of_right x hb.1).trans (congrArg inl (Prod.ext hi hj))
        change naturalEight x ∈ Image
        rw [he, show naturalEight (inl (localKlein i,localKlein j)) =
          targetState (baseIndex i j) from Equiv.ext (base_points_checked i j)]
        exact targetState_mem _
      · rcases Set.mem_insert_iff.mp hg with h | h
        · subst x
          change naturalEight (gA) ∈ Image
          rw [show naturalEight (gA) = targetState 96 from Equiv.ext a_points_checked]
          exact targetState_mem _
        · have hx : x = gT*gS := Set.mem_singleton_iff.mp h
          subst x
          change naturalEight (gT*gS) ∈ Image
          rw [show naturalEight (gT*gS) = targetState 145 from Equiv.ext s_points_checked]
          exact targetState_mem _
    rintro _ ⟨x,rfl⟩
    exact hX x.property

def toImage : Xg →* Image :=
  (naturalEight.comp Xg.subtype).codRestrict Image (by
    intro x
    rw [image_eq_range]
    exact ⟨x,rfl⟩)

theorem toImage_bijective : Function.Bijective toImage := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply naturalEight_injective
    exact congrArg Subtype.val h
  · intro y
    have hm : (y : Equiv.Perm (Fin 8)) ∈ (naturalEight.comp Xg.subtype).range :=
      image_eq_range ▸ y.property
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,Subtype.ext hx⟩

/-- Actual recognition, not a replacement of the original Y4 action by a
historical TF action-class label. -/
def imageEquiv : Image ≃* Xg := (MulEquiv.ofBijective toImage toImage_bijective).symm

end SymmetricSubgroupAsymptotics.FourPairY4TFImage

end

end

section

/-! Exact recognition of the selected Y5 central quotient as the existing
TF Xs group. The original graph target generators and sixteen base vectors
are matched on the original eight coordinates; no normal census is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.FourPairY5TFImage
open FourPairY5CentralGraph TwoFourDiagonal NaturalS4 SemidirectProduct

open FourPairY2TFImage

def generatorLift : Fin 6 → W4 :=
  ![inl (c1,c1)*gS,inl (c3,c3)*gS,gS,inl (c2,c2)*gS,inl (Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2,Equiv.swap 0 1)*gS,inl (Equiv.swap 0 2,Equiv.swap 0 2)*gS]

private theorem lift_pair_checked : ∀ (j : Fin 6) (i : Fin 3),
    pairFun (generatorLift j).left.1 i = pairFun (generatorLift j).left.2 i := by
  decide +kernel
private theorem generator_points_checked : ∀ (j : Fin 6) (x : Fin 8),
    naturalEight (generatorLift j) x = targetGenerators j x := by
  decide +kernel

theorem generatorLift_mem (j : Fin 6) : generatorLift j ∈ Xs :=
  (pairing_eq_iff _ _).mpr (funext (lift_pair_checked j))

def baseIndex : Fin 4 → Fin 4 → Fin 384 :=
  ![![324,103,234,9],![110,333,0,227],![233,10,327,100],![3,224,109,334]]

private theorem base_points_checked : ∀ (i j : Fin 4) (x : Fin 8),
    naturalEight (inl (localKlein i,localKlein j)) x = targetState (baseIndex i j) x := by
  decide +kernel
private theorem a_points_checked : ∀ x : Fin 8,
    naturalEight (gA) x = targetState 29 x := by
  decide +kernel
private theorem t_points_checked : ∀ x : Fin 8,
    naturalEight (gT) x = targetState 117 x := by
  decide +kernel
private theorem s_points_checked : ∀ x : Fin 8,
    naturalEight (gS) x = targetState 332 x := by
  decide +kernel

private theorem targetState_mem (i : Fin 384) : targetState i ∈ Image := by
  have h := certificate.hom_sourceElement i
  change (projection (certificate.sourceElement i) : Equiv.Perm (Fin 8)) = targetState i at h
  rw [← h]
  exact (projection (certificate.sourceElement i)).property

private theorem localKlein_cases (p : Equiv.Perm (Fin 4)) (hp : p ∈ kleinSet) :
    ∃ i : Fin 4, p = localKlein i := by
  rcases kleinSet_cases hp with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

/-- Equality of the actual original target subgroup and the existing TF
natural action range, proved by the two finite generator inclusions. -/
theorem image_eq_range : Image = (naturalEight.comp Xs.subtype).range := by
  apply le_antisymm
  · change Subgroup.closure (Set.range targetGenerators) ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨generatorLift j,generatorLift_mem j⟩,
      Equiv.ext (generator_points_checked j)⟩
  · have hX : Xs ≤ Image.comap naturalEight := by
      rw [Xs_eq_closure]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hb | hg
      · obtain ⟨i,hi⟩ := localKlein_cases x.left.1 hb.2.1
        obtain ⟨j,hj⟩ := localKlein_cases x.left.2 hb.2.2
        have he : x = inl (localKlein i,localKlein j) :=
          (eq_inl_of_right x hb.1).trans (congrArg inl (Prod.ext hi hj))
        change naturalEight x ∈ Image
        rw [he, show naturalEight (inl (localKlein i,localKlein j)) =
          targetState (baseIndex i j) from Equiv.ext (base_points_checked i j)]
        exact targetState_mem _
      · rcases Set.mem_insert_iff.mp hg with h | h
        · subst x
          change naturalEight gA ∈ Image
          rw [show naturalEight gA = targetState 29 from Equiv.ext a_points_checked]
          exact targetState_mem _
        · rcases Set.mem_insert_iff.mp h with h | h
          · subst x
            change naturalEight gT ∈ Image
            rw [show naturalEight gT = targetState 117 from Equiv.ext t_points_checked]
            exact targetState_mem _
          · have hx : x = gS := Set.mem_singleton_iff.mp h
            subst x
            change naturalEight gS ∈ Image
            rw [show naturalEight gS = targetState 332 from Equiv.ext s_points_checked]
            exact targetState_mem _
    rintro _ ⟨x,rfl⟩
    exact hX x.property

def toImage : Xs →* Image :=
  (naturalEight.comp Xs.subtype).codRestrict Image (by
    intro x
    rw [image_eq_range]
    exact ⟨x,rfl⟩)

theorem toImage_bijective : Function.Bijective toImage := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply naturalEight_injective
    exact congrArg Subtype.val h
  · intro y
    have hm : (y : Equiv.Perm (Fin 8)) ∈ (naturalEight.comp Xs.subtype).range :=
      image_eq_range ▸ y.property
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,Subtype.ext hx⟩

/-- Actual recognition, not a replacement of the original Y5 action by a
historical TF action-class label. -/
def imageEquiv : Image ≃* Xs := (MulEquiv.ofBijective toImage toImage_bijective).symm

end SymmetricSubgroupAsymptotics.FourPairY5TFImage

end

end
