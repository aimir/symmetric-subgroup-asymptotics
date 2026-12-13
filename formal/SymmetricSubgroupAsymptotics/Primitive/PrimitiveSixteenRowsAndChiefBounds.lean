import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows11And20Complements
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingSymmetricComplementChiefBounds
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows13And15Complements
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows16And17Complements
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows18And19Complements
section

/-! Literal A8/A7 maps are faithful, by simplicity and one displayed
nonidentity four-bit value. Hence their exact orders and every-chief
abelian-length bounds follow without a finite group or normal census. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSixteenRows11And20ChiefBounds
open PrimitiveAffineDegreeTwoPrimitiveSixteenRows11And20Complements
open BinaryFanoHeptadData BinaryFanoHeptadGenerators BinaryFanoHeptadRepresentation
open AlternatingSymmetricComplementChiefBounds

private theorem image11_nontrivial : complementMap11 b8 ≠ 1 := by
  intro h
  have hh : hom11 b8=1 := congrArg Subtype.val h
  rw [hom11_b8] at hh
  have hv := congrArg (fun r : BinaryFourAffineImage.LinearGroup =>
    r (![1,0,0,0] : BinaryFourAffineImage.Vector)) hh
  exact (by decide : a11 (![1,0,0,0] : BinaryFourAffineImage.Vector) ≠
    (![1,0,0,0] : BinaryFourAffineImage.Vector)) hv

private theorem image20_nontrivial : complementMap20 b7 ≠ 1 := by
  intro h
  have hh : hom7 b7=1 := congrArg Subtype.val h
  rw [hom7_b7] at hh
  have hv := congrArg (fun r : BinaryFourAffineImage.LinearGroup =>
    r (![1,0,0,0] : BinaryFourAffineImage.Vector)) hh
  exact (by decide : b20 (![1,0,0,0] : BinaryFourAffineImage.Vector) ≠
    (![1,0,0,0] : BinaryFourAffineImage.Vector)) hv

theorem complementMap11_injective : Function.Injective complementMap11 := by
  letI := alternatingGroup.isSimpleGroup (α := Fin 8) (by norm_num)
  exact simple_hom_injective complementMap11 ⟨b8,image11_nontrivial⟩

theorem complementMap20_injective : Function.Injective complementMap20 := by
  letI := alternatingGroup.isSimpleGroup (α := Fin 7) (by norm_num)
  exact simple_hom_injective complementMap20 ⟨b7,image20_nontrivial⟩

def complementEquiv11 : alternatingGroup (Fin 8) ≃* R11 :=
  MulEquiv.ofBijective complementMap11 ⟨complementMap11_injective,complementMap11_surjective⟩
def complementEquiv20 : alternatingGroup (Fin 7) ≃* R20 :=
  MulEquiv.ofBijective complementMap20 ⟨complementMap20_injective,complementMap20_surjective⟩

theorem card11 : Nat.card R11=20160 := by
  calc
    Nat.card R11=Nat.card (alternatingGroup (Fin 8)) := Nat.card_congr complementEquiv11.symm.toEquiv
    _=20160 := by simpa only [Nat.card_fin] using! (nat_card_alternatingGroup (α := Fin 8))

theorem card20 : Nat.card R20=2520 := by
  calc
    Nat.card R20=Nat.card (alternatingGroup (Fin 7)) := Nat.card_congr complementEquiv20.symm.toEquiv
    _=2520 := by simpa only [Nat.card_fin] using! (nat_card_alternatingGroup (α := Fin 7))

theorem chief11 (s : ActualChiefSeries R11) : actualChiefSeriesAbelianLength s ≤ 0 :=
  alternating_equiv_chief_bound 8 (by decide) complementEquiv11.symm s

theorem chief20 (s : ActualChiefSeries R20) : actualChiefSeriesAbelianLength s ≤ 0 :=
  alternating_equiv_chief_bound 7 (by decide) complementEquiv20.symm s

end SymmetricSubgroupAsymptotics.PrimitiveSixteenRows11And20ChiefBounds

end

end

section

/-! Actual row13/15 source equivalences and all-chief bounds. Faithfulness
is bound to one original generator value, not the nominal group name. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSixteenRows13And15ChiefBounds
open PrimitiveAffineDegreeTwoPrimitiveSixteenRows13And15Complements
open AlternatingSymmetricComplementChiefBounds
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

private theorem nontrivial13 : hom13 sourceCycle ≠ 1 := by
  intro h
  have hh : BinaryFourAffineImage.linearPerm (hom13 sourceCycle)=1 := by rw [h,map_one]
  rw [hom13_alpha_original] at hh
  exact (by decide +kernel : DegreeTwoPrimitiveSixteenInterfaces.row13Generators 0 1 ≠ 1)
    (congrArg (fun p : Equiv.Perm (Fin 16) => p 1) hh)

private theorem nontrivial15 : hom15 sourceCycle ≠ 1 := by
  intro h
  have hh : BinaryFourAffineImage.linearPerm (hom15 sourceCycle)=1 := by rw [h,map_one]
  rw [hom15_alpha_original] at hh
  exact (by decide +kernel : DegreeTwoPrimitiveSixteenInterfaces.row15Generators 0 1 ≠ 1)
    (congrArg (fun p : Equiv.Perm (Fin 16) => p 1) hh)

theorem complementMap13_injective : Function.Injective complementMap13 := by
  apply symmetric_hom_injective (n := 5) (by decide)
  refine ⟨⟨sourceCycle,FivePointSixConfigurationAction.a_even⟩,?_⟩
  intro h
  exact nontrivial13 (congrArg Subtype.val h)

theorem complementMap15_injective : Function.Injective complementMap15 := by
  letI := alternatingGroup.isSimpleGroup (α := Fin 5) (by norm_num)
  apply simple_hom_injective
  refine ⟨⟨sourceCycle,FivePointSixConfigurationAction.a_even⟩,?_⟩
  intro h
  exact nontrivial15 (congrArg Subtype.val h)

def complementEquiv13 : Equiv.Perm (Fin 5) ≃* R13 :=
  MulEquiv.ofBijective complementMap13 ⟨complementMap13_injective,complementMap13_surjective⟩
def complementEquiv15 : alternatingGroup (Fin 5) ≃* R15 :=
  MulEquiv.ofBijective complementMap15 ⟨complementMap15_injective,complementMap15_surjective⟩

theorem card13 : Nat.card R13=120 := by
  calc
    _=Nat.card (Equiv.Perm (Fin 5)) := Nat.card_congr complementEquiv13.symm.toEquiv
    _=120 := by norm_num [Nat.card_eq_fintype_card,Fintype.card_perm]

theorem card15 : Nat.card R15=60 := by
  calc
    _=Nat.card (alternatingGroup (Fin 5)) := Nat.card_congr complementEquiv15.symm.toEquiv
    _=60 := by simpa only [Nat.card_fin] using! (nat_card_alternatingGroup (α := Fin 5))

theorem chief13 (s : ActualChiefSeries R13) : actualChiefSeriesAbelianLength s ≤ 1 :=
  symmetric_equiv_chief_bound 5 (by decide) complementEquiv13.symm s

theorem chief15 (s : ActualChiefSeries R15) : actualChiefSeriesAbelianLength s ≤ 0 :=
  alternating_equiv_chief_bound 5 (by decide) complementEquiv15.symm s

end SymmetricSubgroupAsymptotics.PrimitiveSixteenRows13And15ChiefBounds

end

end

section

/-! Actual row16/17 source equivalences and all-chief bounds. Faithfulness
is bound to one original generator value, not the nominal group name. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSixteenRows16And17ChiefBounds
open PrimitiveAffineDegreeTwoPrimitiveSixteenRows16And17Complements
open AlternatingSymmetricComplementChiefBounds
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

private theorem nontrivial16 : hom16 BinarySixDeletedRepresentation.alpha ≠ 1 := by
  intro h
  have hh : BinaryFourAffineImage.linearPerm (hom16 BinarySixDeletedRepresentation.alpha)=1 := by rw [h,map_one]
  rw [hom16_alpha_original] at hh
  exact (by decide +kernel : DegreeTwoPrimitiveSixteenInterfaces.row16Generators 0 1 ≠ 1)
    (congrArg (fun p : Equiv.Perm (Fin 16) => p 1) hh)

private theorem nontrivial17 : hom17 BinarySixDeletedRepresentation.alpha ≠ 1 := by
  intro h
  have hh : BinaryFourAffineImage.linearPerm (hom17 BinarySixDeletedRepresentation.alpha)=1 := by rw [h,map_one]
  rw [hom17_alpha_original] at hh
  exact (by decide +kernel : DegreeTwoPrimitiveSixteenInterfaces.row17Generators 0 1 ≠ 1)
    (congrArg (fun p : Equiv.Perm (Fin 16) => p 1) hh)

theorem complementMap16_injective : Function.Injective complementMap16 := by
  apply symmetric_hom_injective (n := 6) (by decide)
  refine ⟨⟨BinarySixDeletedRepresentation.alpha,SixPointAlternatingSymmetricGenerators.alpha_even⟩,?_⟩
  intro h
  exact nontrivial16 (congrArg Subtype.val h)

theorem complementMap17_injective : Function.Injective complementMap17 := by
  letI := alternatingGroup.isSimpleGroup (α := Fin 6) (by norm_num)
  apply simple_hom_injective
  refine ⟨⟨BinarySixDeletedRepresentation.alpha,SixPointAlternatingSymmetricGenerators.alpha_even⟩,?_⟩
  intro h
  exact nontrivial17 (congrArg Subtype.val h)

def complementEquiv16 : Equiv.Perm (Fin 6) ≃* R16 :=
  MulEquiv.ofBijective complementMap16 ⟨complementMap16_injective,complementMap16_surjective⟩
def complementEquiv17 : alternatingGroup (Fin 6) ≃* R17 :=
  MulEquiv.ofBijective complementMap17 ⟨complementMap17_injective,complementMap17_surjective⟩

theorem card16 : Nat.card R16=720 := by
  calc
    _=Nat.card (Equiv.Perm (Fin 6)) := Nat.card_congr complementEquiv16.symm.toEquiv
    _=720 := by norm_num [Nat.card_eq_fintype_card,Fintype.card_perm]

theorem card17 : Nat.card R17=360 := by
  calc
    _=Nat.card (alternatingGroup (Fin 6)) := Nat.card_congr complementEquiv17.symm.toEquiv
    _=360 := by simpa only [Nat.card_fin] using! (nat_card_alternatingGroup (α := Fin 6))

theorem chief16 (s : ActualChiefSeries R16) : actualChiefSeriesAbelianLength s ≤ 1 :=
  symmetric_equiv_chief_bound 6 (by decide) complementEquiv16.symm s

theorem chief17 (s : ActualChiefSeries R17) : actualChiefSeriesAbelianLength s ≤ 0 :=
  alternating_equiv_chief_bound 6 (by decide) complementEquiv17.symm s

end SymmetricSubgroupAsymptotics.PrimitiveSixteenRows16And17ChiefBounds

end

end

section

/-! Actual row18/19 source equivalences and all-chief bounds. Faithfulness
is bound to one original generator value, not the nominal group name. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSixteenRows18And19ChiefBounds
open PrimitiveAffineDegreeTwoPrimitiveSixteenRows18And19Complements
open AlternatingSymmetricComplementChiefBounds BinaryFiveFrameRepresentation

private theorem cycle_image_nontrivial : hom cycle ≠ 1 := by
  intro h
  rw [hom_cycle] at h
  have hv := congrArg (fun r : LinearGroup => r (![1,0,0,0] : Vector)) h
  exact (by decide +kernel :
    PrimitiveAffineDegreeTwoPrimitiveSixteenRow1AffineSocles.cycle (![1,0,0,0] : Vector) ≠
      (![1,0,0,0] : Vector)) hv

theorem complementMap18_injective : Function.Injective complementMap18 := by
  apply symmetric_hom_injective (n := 5) (by decide)
  refine ⟨⟨cycle,cycle_even⟩,?_⟩
  intro h
  exact cycle_image_nontrivial (congrArg Subtype.val h)

theorem complementMap19_injective : Function.Injective complementMap19 := by
  letI := alternatingGroup.isSimpleGroup (α := Fin 5) (by norm_num)
  apply simple_hom_injective
  refine ⟨⟨cycle,cycle_even⟩,?_⟩
  intro h
  exact cycle_image_nontrivial (congrArg Subtype.val h)

def complementEquiv18 : Equiv.Perm (Fin 5) ≃* R18 :=
  MulEquiv.ofBijective complementMap18 ⟨complementMap18_injective,complementMap18_surjective⟩
def complementEquiv19 : alternatingGroup (Fin 5) ≃* R19 :=
  MulEquiv.ofBijective complementMap19 ⟨complementMap19_injective,complementMap19_surjective⟩

theorem card18 : Nat.card R18=120 := by
  calc
    _=Nat.card (Equiv.Perm (Fin 5)) := Nat.card_congr complementEquiv18.symm.toEquiv
    _=120 := by norm_num [Nat.card_eq_fintype_card,Fintype.card_perm]

theorem card19 : Nat.card R19=60 := by
  calc
    _=Nat.card (alternatingGroup (Fin 5)) := Nat.card_congr complementEquiv19.symm.toEquiv
    _=60 := by simpa only [Nat.card_fin] using! (nat_card_alternatingGroup (α := Fin 5))

theorem chief18 (s : ActualChiefSeries R18) : actualChiefSeriesAbelianLength s ≤ 1 :=
  symmetric_equiv_chief_bound 5 (by decide) complementEquiv18.symm s

theorem chief19 (s : ActualChiefSeries R19) : actualChiefSeriesAbelianLength s ≤ 0 :=
  alternating_equiv_chief_bound 5 (by decide) complementEquiv19.symm s

end SymmetricSubgroupAsymptotics.PrimitiveSixteenRows18And19ChiefBounds

end

end
