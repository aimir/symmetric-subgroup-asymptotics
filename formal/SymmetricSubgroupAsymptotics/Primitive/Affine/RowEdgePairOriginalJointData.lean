import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingEdgePairFrameJointData
import SymmetricSubgroupAsymptotics.SimpleGroups.Alternating.AlternatingEdgeTopRecognition
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveThreeBlockNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFlipNormNaturalFamily
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorWord
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairAverageNaturalFamily
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveFullPairKernelNaturalFamily
section

-- Selected physical receipt; original source SHA256 64959c6bb0c4776f35c34e68bce97840c6cddc553351d12cfc780505c853dbd3.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row57EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,3,7,9,5,1,11,4,8,10,6,2] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(5,0),(5,1),(1,0),(1,1),(4,0),(4,1),(2,0),(2,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![0,2,3,1]
  invFun := ![0,3,1,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,2,1,0]
  invFun := ![3,2,1,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 3 → Top := ![code0,code1,code2]
def tops : Fin 3 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row57Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row57Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row57Generators tops preserves
private theorem generator_top (i : Fin 3) :
    pairFrame.top (closureGenerators row57Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row57Generators tops preserves i
private theorem inside : ∀ u : row57Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row57Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def wa : row57Interface.top := (closureGenerators row57Generators 1)
private def wb : row57Interface.top := (closureGenerators row57Generators 2)*(closureGenerators row57Generators 1)*(closureGenerators row57Generators 2)
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  simp only [wa,generator_top]
  decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  let g1 : row57Interface.top := closureGenerators row57Generators 1
  let g2 : row57Interface.top := closureGenerators row57Generators 2
  change pairFrame.top ((g2*g1)*g2) = _
  have h1 : pairFrame.top g1=tops 1 := generator_top 1
  have h2 : pairFrame.top g2=tops 2 := generator_top 2
  calc
    pairFrame.top ((g2*g1)*g2) = pairFrame.top (g2*g1)*pairFrame.top g2 :=
      pairFrame.top.map_mul (g2*g1) g2
    _ = (pairFrame.top g2*pairFrame.top g1)*pairFrame.top g2 :=
      congrArg (fun y => y*pairFrame.top g2) (pairFrame.top.map_mul g2 g1)
    _ = (tops 2*tops 1)*tops 2 := by rw [h1,h2]
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel

def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row57Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row57Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      DegreeTwoTwelveThreeBlockNaturalFamily.row57Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row57EdgePairOriginalJointData

end

end

section

-- Selected physical receipt; original source SHA256 64959c6bb0c4776f35c34e68bce97840c6cddc553351d12cfc780505c853dbd3.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row88EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,1,3,9,7,5,11,2,4,10,8,6] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(1,0),(1,1),(2,0),(2,1),(5,0),(5,1),(4,0),(4,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,0,2,1]
  invFun := ![1,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code3 : Top := ⟨{
  toFun := ![2,0,1,3]
  invFun := ![1,2,0,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 4 → Top := ![code0,code1,code2,code3]
def tops : Fin 4 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row88Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row88Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row88Generators tops preserves
private theorem generator_top (i : Fin 4) :
    pairFrame.top (closureGenerators row88Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row88Generators tops preserves i
private theorem inside : ∀ u : row88Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row88Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def originalAlphabet : Fin 4 → row88Interface.top := closureGenerators row88Generators
private def aWord : FiniteGeneratorWord (Fin 4) := (.mul (.generator 2) (.inv (.generator 3)))
private def bWord : FiniteGeneratorWord (Fin 4) := (.generator 3)
private def wa : row88Interface.top := aWord.eval originalAlphabet
private def wb : row88Interface.top := bWord.eval originalAlphabet
private theorem alphabet_top : (fun i => pairFrame.top (originalAlphabet i))=tops :=
  funext generator_top
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  calc
    pairFrame.top wa = aWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet aWord
    _ = aWord.eval tops := congrArg (fun g => aWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  calc
    pairFrame.top wb = bWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet bWord
    _ = bWord.eval tops := congrArg (fun g => bWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel


def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row88Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row88Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      PrimitiveAffineDegreeTwoTwelveFlipNormNaturalFamily.row88Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row88EdgePairOriginalJointData

end

end

section

-- Selected physical receipt; original source SHA256 64959c6bb0c4776f35c34e68bce97840c6cddc553351d12cfc780505c853dbd3.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row92EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,1,3,9,7,5,11,2,4,10,8,6] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(1,0),(1,1),(2,0),(2,1),(5,0),(5,1),(4,0),(4,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,0,2,1]
  invFun := ![1,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code3 : Top := ⟨{
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 4 → Top := ![code0,code1,code2,code3]
def tops : Fin 4 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row92Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row92Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row92Generators tops preserves
private theorem generator_top (i : Fin 4) :
    pairFrame.top (closureGenerators row92Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row92Generators tops preserves i
private theorem inside : ∀ u : row92Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row92Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def originalAlphabet : Fin 4 → row92Interface.top := closureGenerators row92Generators
private def aWord : FiniteGeneratorWord (Fin 4) := (.mul (.generator 3) (.inv (.generator 2)))
private def bWord : FiniteGeneratorWord (Fin 4) := (.mul (.mul (.generator 2) (.generator 3)) (.generator 2))
private def wa : row92Interface.top := aWord.eval originalAlphabet
private def wb : row92Interface.top := bWord.eval originalAlphabet
private theorem alphabet_top : (fun i => pairFrame.top (originalAlphabet i))=tops :=
  funext generator_top
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  calc
    pairFrame.top wa = aWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet aWord
    _ = aWord.eval tops := congrArg (fun g => aWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  calc
    pairFrame.top wb = bWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet bWord
    _ = bWord.eval tops := congrArg (fun g => bWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel


def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row92Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row92Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      PrimitiveAffineDegreeTwoTwelvePairAverageNaturalFamily.row92Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row92EdgePairOriginalJointData

end

end

section

-- Selected physical receipt; original source SHA256 64959c6bb0c4776f35c34e68bce97840c6cddc553351d12cfc780505c853dbd3.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row93EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,1,3,9,7,5,11,2,4,10,8,6] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(1,0),(1,1),(2,0),(2,1),(5,0),(5,1),(4,0),(4,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,0,2,1]
  invFun := ![1,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code3 : Top := ⟨{
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 4 → Top := ![code0,code1,code2,code3]
def tops : Fin 4 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row93Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row93Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row93Generators tops preserves
private theorem generator_top (i : Fin 4) :
    pairFrame.top (closureGenerators row93Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row93Generators tops preserves i
private theorem inside : ∀ u : row93Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row93Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def originalAlphabet : Fin 4 → row93Interface.top := closureGenerators row93Generators
private def aWord : FiniteGeneratorWord (Fin 4) := (.mul (.generator 3) (.inv (.generator 2)))
private def bWord : FiniteGeneratorWord (Fin 4) := (.mul (.mul (.generator 2) (.generator 3)) (.generator 2))
private def wa : row93Interface.top := aWord.eval originalAlphabet
private def wb : row93Interface.top := bWord.eval originalAlphabet
private theorem alphabet_top : (fun i => pairFrame.top (originalAlphabet i))=tops :=
  funext generator_top
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  calc
    pairFrame.top wa = aWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet aWord
    _ = aWord.eval tops := congrArg (fun g => aWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  calc
    pairFrame.top wb = bWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet bWord
    _ = bWord.eval tops := congrArg (fun g => bWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel


def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row93Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row93Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      PrimitiveAffineDegreeTwoTwelvePairAverageNaturalFamily.row93Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row93EdgePairOriginalJointData

end

end

section

-- Selected physical receipt; original source SHA256 b3d51c779c0a32d712ef19cb0085689db28b629858df3bda1d8419af77cb488e.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row144EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,1,3,9,7,5,11,2,4,10,8,6] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(1,0),(1,1),(2,0),(2,1),(5,0),(5,1),(4,0),(4,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,0,2,1]
  invFun := ![1,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 3 → Top := ![code0,code1,code2]
def tops : Fin 3 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row144Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row144Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row144Generators tops preserves
private theorem generator_top (i : Fin 3) :
    pairFrame.top (closureGenerators row144Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row144Generators tops preserves i
private theorem inside : ∀ u : row144Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row144Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def originalAlphabet : Fin 3 → row144Interface.top := closureGenerators row144Generators
private def aWord : FiniteGeneratorWord (Fin 3) := (.mul (.generator 1) (.inv (.generator 2)))
private def bWord : FiniteGeneratorWord (Fin 3) := (.mul (.mul (.generator 1) (.inv (.generator 2))) (.generator 1))
private def wa : row144Interface.top := aWord.eval originalAlphabet
private def wb : row144Interface.top := bWord.eval originalAlphabet
private theorem alphabet_top : (fun i => pairFrame.top (originalAlphabet i))=tops :=
  funext generator_top
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  calc
    pairFrame.top wa = aWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet aWord
    _ = aWord.eval tops := congrArg (fun g => aWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  calc
    pairFrame.top wb = bWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet bWord
    _ = bWord.eval tops := congrArg (fun g => bWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel


def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row144Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row144Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      DegreeTwoTwelveThreeBlockNaturalFamily.row144Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row144EdgePairOriginalJointData

end

end

section

-- Selected physical receipt; original source SHA256 5bba087a10656f737a5c92bb963be68cb7896a62016ad08e6f6272d14d13078d.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row188EdgePairOriginalJointData
open Non2UnipotentPrefixFiniteMenu
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
open AlternatingEdgeOriginalProjectorHeads (Top)

def pointChart : Fin 6 × ZMod 2 ≃ Fin 12 where
  toFun z := (![0,1,3,9,7,5,11,2,4,10,8,6] : Fin 12 → Fin 12) ⟨z.1.val+6*z.2.val,by have h:=z.2.val_lt; omega⟩
  invFun := ![(0,0),(1,0),(1,1),(2,0),(2,1),(5,0),(5,1),(4,0),(4,1),(3,0),(3,1),(0,1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def code0 : Top := ⟨{
  toFun := ![0,1,2,3]
  invFun := ![0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code1 : Top := ⟨{
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
private def code2 : Top := ⟨{
  toFun := ![3,0,2,1]
  invFun := ![1,3,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }, by change Equiv.Perm.sign _=1; decide +kernel⟩
def codes : Fin 3 → Top := ![code0,code1,code2]
def tops : Fin 3 → Equiv.Perm (Fin 6) := fun i => SymmetricFourTwelvePointSocles.edge (codes i).val
private theorem preserves : ∀ i, BinaryPairFrame.Preserves pointChart (row188Generators i) (tops i) := by
  unfold BinaryPairFrame.Preserves
  decide +kernel

def pairFrame : BinaryPairFrame row188Interface.top (Fin 6) :=
  BinaryPairFrame.ofGenerators pointChart row188Generators tops preserves
private theorem generator_top (i : Fin 3) :
    pairFrame.top (closureGenerators row188Generators i)=tops i :=
  BinaryPairFrame.ofGenerators_top_generator pointChart row188Generators tops preserves i
private theorem inside : ∀ u : row188Interface.top, ∃ p : Top,
    SymmetricFourTwelvePointSocles.edge p.val=pairFrame.top u := by
  have hr : pairFrame.top.range ≤
      (SymmetricFourTwelvePointSocles.edge.comp (alternatingGroup (Fin 4)).subtype).range := by
    rw [show pairFrame.top.range=Subgroup.closure (Set.range tops) from
      BinaryPairFrame.ofGenerators_top_range pointChart row188Generators tops preserves]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨codes i,rfl⟩
  intro u
  exact hr ⟨u,rfl⟩
private def originalAlphabet : Fin 3 → row188Interface.top := closureGenerators row188Generators
private def aWord : FiniteGeneratorWord (Fin 3) := (.mul (.generator 1) (.inv (.generator 2)))
private def bWord : FiniteGeneratorWord (Fin 3) := (.mul (.mul (.generator 1) (.inv (.generator 2))) (.generator 1))
private def wa : row188Interface.top := aWord.eval originalAlphabet
private def wb : row188Interface.top := bWord.eval originalAlphabet
private theorem alphabet_top : (fun i => pairFrame.top (originalAlphabet i))=tops :=
  funext generator_top
private theorem ha : pairFrame.top wa=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by
  calc
    pairFrame.top wa = aWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet aWord
    _ = aWord.eval tops := congrArg (fun g => aWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.a := by decide +kernel
private theorem hb : pairFrame.top wb=SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by
  calc
    pairFrame.top wb = bWord.eval (fun i => pairFrame.top (originalAlphabet i)) :=
      FiniteGeneratorWord.map_eval pairFrame.top originalAlphabet bWord
    _ = bWord.eval tops := congrArg (fun g => bWord.eval g) alphabet_top
    _ = SymmetricFourTwelvePointSocles.edge FourPointAlternatingGeneratorCover.b := by decide +kernel


def topEquiv : Top ≃* pairFrame.top.range :=
  AlternatingEdgeTopRecognition.equiv pairFrame.top inside wa wb ha hb

def flexibleData : DegreeTwoTwelveFlexibleProfiles.Data row188Interface :=
  DegreeTwoTwelveFlexibleProfiles.Data.ofExact
    (AlternatingEdgePairFrameJointData.jointData row188Interface pairFrame topEquiv
      (fun p => AlternatingEdgeTopRecognition.equiv_apply pairFrame.top inside wa wb ha hb p)
      PrimitiveAffineDegreeTwoTwelveFullPairKernelNaturalFamily.row188Natural) (by decide +kernel)

end SymmetricSubgroupAsymptotics.Row188EdgePairOriginalJointData

end

end
