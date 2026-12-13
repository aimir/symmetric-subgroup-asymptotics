import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.TwelvePointRemainingStructuralTernarySplitJointData
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryFourBlockMetacyclicModel
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveSharedNaturalWitnesses
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveTwoTernaryPairNaturalFamily
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.QuaternionEightNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelveTernaryKleinNaturalFamily
section

/-! Selected row34: actual coordinate-dependent D8 complement, with two
retained Schreier translations. No original-group or normal enumeration. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow34TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := TernaryFourBlockMetacyclicModel.Complement true

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![3,2,0,1,6,7,5,4] : Fin 8 → Fin 8) i
  invFun i := (![2,3,1,0,7,6,4,5] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![4,5,6,7,0,1,2,3] : Fin 8 → Fin 8) i
  invFun i := (![4,5,6,7,0,1,2,3] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun h := rotation ^ h.left.toAdd.val * reflection ^ h.right.toAdd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,0,2]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceH : Fin 2 → H := ![inr (Multiplicative.ofAdd 1),
  inl (Multiplicative.ofAdd (-1)) * inr (Multiplicative.ofAdd 1)]
def offsets : Fin 2 → Fin 4 → ZMod 3 := ![![1,1,0,0],![1,0,0,1]]
def lifts (j : Fin 2) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩

theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row34Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 2) :=
  ![[],[0,1,0,1],[1,0],[0,1],[0],[1,0,1],[0,1,0],[1]]
def coefficients : Fin 8 → Fin 2 → ℕ :=
  ![![0,0],![1,2],![2,2],![1,0],![2,2],![1,0],![0,1],![1,1]]
def word (w : List (Fin 2)) : Model := (w.map lifts).prod
def basis0 : Model := word [0,1,0,1] * lifts 0 * (word [1,0,1])⁻¹
def basis1 : Model := lifts 0 * lifts 0

theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1)⁻¹ *
      word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 2)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have h0 : lifts 0 ∈ D := Subgroup.subset_closure (Set.mem_range_self 0)
  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem _) h0) (D.inv_mem (word_mem _))
  have hb1 : basis1 ∈ D := D.mul_mem h0 h0
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _)))
    (word_mem _)

theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel

theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  letI := hL
  exact exists_normal_generating_tuple_of_normalGen_le L
    (TernaryFourBlockMetacyclicModel.complement_normalGen true L hL)

def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row34Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row34Generators binding complement_mem
    (TernaryFourBlockMetacyclicModel.complement_coprime true) 0 block_transitive normal_tuples
    row34Interface rfl DegreeTwoTwelveSharedNaturalWitnesses.row34Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow34TernaryPilot

end

end

section

/-! Selected row40: actual coordinate-dependent C4 × C2 complement, with two
retained Schreier translations. No original-group or normal enumeration. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow40TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := TernaryFourBlockMetacyclicModel.Complement false

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![5,4,6,7,0,1,3,2] : Fin 8 → Fin 8) i
  invFun i := (![4,5,7,6,1,0,2,3] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![6,7,4,5,2,3,0,1] : Fin 8 → Fin 8) i
  invFun i := (![6,7,4,5,2,3,0,1] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun h := rotation ^ h.left.toAdd.val * reflection ^ h.right.toAdd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,0,2]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceH : Fin 4 → H := ![1, inl (Multiplicative.ofAdd 2),
  inl (Multiplicative.ofAdd 1), inr (Multiplicative.ofAdd 1)]

def offsets : Fin 4 → Fin 4 → ZMod 3 := ![![1,0,0,1],![0,2,2,1],![2,0,1,1],![1,0,0,2]]

def lifts (j : Fin 4) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩

theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row40Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 4) :=
  ![[],[1],[1,2,3],[2,3],[1,2],[2],[3],[1,3]]

def coefficients : Fin 8 → Fin 2 → ℕ :=
  ![![0,0],![0,2],![1,1],![2,1],![1,1],![2,1],![0,0],![0,2]]

def word (w : List (Fin 4)) : Model := (w.map lifts).prod
def basis0 : Model := word [] * lifts 0 * (word [])⁻¹
def basis1 : Model := word [1,2,3] * lifts 0 * (word [1,2,3])⁻¹

theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1)⁻¹ *
      word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 4)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have h0 : lifts 0 ∈ D := Subgroup.subset_closure (Set.mem_range_self 0)
  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem []) h0) (D.inv_mem (word_mem []))
  have hb1 : basis1 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [1,2,3]) h0) (D.inv_mem (word_mem [1,2,3]))
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _)))
    (word_mem _)

theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel

theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  letI := hL
  exact exists_normal_generating_tuple_of_normalGen_le L
    (TernaryFourBlockMetacyclicModel.complement_normalGen false L hL)

def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row40Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row40Generators binding complement_mem
    (TernaryFourBlockMetacyclicModel.complement_coprime false) 0 block_transitive normal_tuples
    row40Interface rfl PrimitiveAffineDegreeTwoTwelveTwoTernaryPairNaturalFamily.row40Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow40TernaryPilot

end

end

section

/-! Selected original row47; actual signed complement, original words and gauge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow47TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := QuaternionGroup 2

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![3,2,0,1,6,7,5,4] : Fin 8 → Fin 8) i
  invFun i := (![2,3,1,0,7,6,4,5] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![6,7,5,4,2,3,1,0] : Fin 8 → Fin 8) i
  invFun i := (![7,6,4,5,3,2,0,1] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun
    | .a i => rotation ^ i.val
    | .xa i => reflection * rotation ^ i.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,1,2]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel


def sourceH : Fin 4 → H := ![1,QuaternionGroup.a 2,QuaternionGroup.a 1,QuaternionGroup.xa 0]
def offsets : Fin 4 → Fin 4 → ZMod 3 := ![![0,1,1,1],![1,2,0,1],![1,0,2,2],![1,1,1,0]]
def lifts (j : Fin 4) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩
theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row47Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 4) := ![[],[1],[1,2],[2],[3,2],[2,3],[3],[1,3]]
def coefficients : Fin 8 → Fin 2 → ℕ := ![![0,0],![2,2],![2,0],![0,2],![1,2],![1,0],![2,1],![0,1]]
def word (w : List (Fin 4)) : Model := (w.map lifts).prod
def basis0 : Model := word [] * lifts 0 * (word [])⁻¹
def basis1 : Model := word [1,2] * lifts 0 * (word [1,2])⁻¹
theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1)⁻¹ * word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 4)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have hg (j : Fin 4) : lifts j ∈ D := Subgroup.subset_closure (Set.mem_range_self j)

  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem []) (hg 0)) (D.inv_mem (word_mem []))
  have hb1 : basis1 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [1,2]) (hg 0)) (D.inv_mem (word_mem [1,2]))
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _))) (word_mem _)
theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel
theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  exact QuaternionEightNormalGenerators.normal_generating_pairs L hL
def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row47Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row47Generators binding complement_mem
    (QuaternionEightNormalGenerators.coprime_three) 0 block_transitive normal_tuples
    row47Interface rfl PrimitiveAffineDegreeTwoTwelveTernaryKleinNaturalFamily.row47Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow47TernaryPilot
end

end

section

/-! Selected original row171; actual signed complement, original words and gauge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow171TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := TernaryFourBlockMetacyclicModel.Complement false

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![4,5,6,7,1,0,3,2] : Fin 8 → Fin 8) i
  invFun i := (![5,4,7,6,0,1,2,3] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![2,3,0,1,6,7,4,5] : Fin 8 → Fin 8) i
  invFun i := (![2,3,0,1,6,7,4,5] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun h := rotation ^ h.left.toAdd.val * reflection ^ h.right.toAdd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,0,0]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel


def sourceH : Fin 4 → H := ![1,inl (Multiplicative.ofAdd 2),inr (Multiplicative.ofAdd 1),inl (Multiplicative.ofAdd 1)]
def offsets : Fin 4 → Fin 4 → ZMod 3 := ![![0,0,0,1],![1,2,0,1],![1,2,1,2],![2,0,1,1]]
def lifts (j : Fin 4) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩
theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row171Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 4) := ![[],[1],[2],[1,2],[3],[1,3],[2,3],[1,2,3]]
def coefficients : Fin 8 → Fin 4 → ℕ := ![![0,0,0,0],![1,0,1,2],![2,1,1,2],![2,2,0,0],![1,1,0,1],![0,2,1,1],![0,2,2,2],![1,1,2,0]]
def word (w : List (Fin 4)) : Model := (w.map lifts).prod
def basis0 : Model := word [] * lifts 0 * (word [])⁻¹
def basis1 : Model := word [2] * lifts 0 * (word [2])⁻¹
def basis2 : Model := word [3] * lifts 0 * (word [3])⁻¹
def basis3 : Model := word [2,3] * lifts 0 * (word [2,3])⁻¹
theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1 * basis2 ^ coefficients (signed h 0) 2 * basis3 ^ coefficients (signed h 0) 3)⁻¹ * word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 4)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have hg (j : Fin 4) : lifts j ∈ D := Subgroup.subset_closure (Set.mem_range_self j)

  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem []) (hg 0)) (D.inv_mem (word_mem []))
  have hb1 : basis1 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [2]) (hg 0)) (D.inv_mem (word_mem [2]))
  have hb2 : basis2 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [3]) (hg 0)) (D.inv_mem (word_mem [3]))
  have hb3 : basis3 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [2,3]) (hg 0)) (D.inv_mem (word_mem [2,3]))
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.mul_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _)) (D.pow_mem hb2 _)) (D.pow_mem hb3 _))) (word_mem _)
theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel
theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  letI := hL
  exact exists_normal_generating_tuple_of_normalGen_le L
    (TernaryFourBlockMetacyclicModel.complement_normalGen false L hL)
def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row171Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row171Generators binding complement_mem
    (TernaryFourBlockMetacyclicModel.complement_coprime false) 0 block_transitive normal_tuples
    row171Interface rfl PrimitiveAffineDegreeTwoTwelveTernaryKleinNaturalFamily.row171Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow171TernaryPilot
end

end

section

/-! Selected original row172; actual signed complement, original words and gauge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow172TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := TernaryFourBlockMetacyclicModel.Complement true

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![6,7,5,4,2,3,1,0] : Fin 8 → Fin 8) i
  invFun i := (![7,6,4,5,3,2,0,1] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![2,3,0,1,6,7,4,5] : Fin 8 → Fin 8) i
  invFun i := (![2,3,0,1,6,7,4,5] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun h := rotation ^ h.left.toAdd.val * reflection ^ h.right.toAdd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,0,0]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel


def sourceH : Fin 4 → H := ![1,inl (Multiplicative.ofAdd 2),inr (Multiplicative.ofAdd 1),inr (Multiplicative.ofAdd 1) * inl (Multiplicative.ofAdd 1)]
def offsets : Fin 4 → Fin 4 → ZMod 3 := ![![0,0,0,1],![1,2,0,1],![1,2,1,2],![2,0,1,0]]
def lifts (j : Fin 4) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩
theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row172Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 4) := ![[],[1],[2],[1,2],[3],[1,3],[2,3],[3,2]]
def coefficients : Fin 8 → Fin 4 → ℕ := ![![0,0,0,0],![1,0,1,2],![2,1,1,2],![2,2,0,0],![0,1,0,1],![1,2,1,1],![0,1,2,2],![1,2,2,0]]
def word (w : List (Fin 4)) : Model := (w.map lifts).prod
def basis0 : Model := word [] * lifts 0 * (word [])⁻¹
def basis1 : Model := word [2] * lifts 0 * (word [2])⁻¹
def basis2 : Model := word [3] * lifts 0 * (word [3])⁻¹
def basis3 : Model := word [2,3] * lifts 0 * (word [2,3])⁻¹
theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1 * basis2 ^ coefficients (signed h 0) 2 * basis3 ^ coefficients (signed h 0) 3)⁻¹ * word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 4)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have hg (j : Fin 4) : lifts j ∈ D := Subgroup.subset_closure (Set.mem_range_self j)

  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem []) (hg 0)) (D.inv_mem (word_mem []))
  have hb1 : basis1 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [2]) (hg 0)) (D.inv_mem (word_mem [2]))
  have hb2 : basis2 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [3]) (hg 0)) (D.inv_mem (word_mem [3]))
  have hb3 : basis3 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [2,3]) (hg 0)) (D.inv_mem (word_mem [2,3]))
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.mul_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _)) (D.pow_mem hb2 _)) (D.pow_mem hb3 _))) (word_mem _)
theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel
theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  letI := hL
  exact exists_normal_generating_tuple_of_normalGen_le L
    (TernaryFourBlockMetacyclicModel.complement_normalGen true L hL)
def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row172Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row172Generators binding complement_mem
    (TernaryFourBlockMetacyclicModel.complement_coprime true) 0 block_transitive normal_tuples
    row172Interface rfl PrimitiveAffineDegreeTwoTwelveTernaryKleinNaturalFamily.row172Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow172TernaryPilot
end

end

section

/-! Selected original row174; actual signed complement, original words and gauge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow174TernaryPilot
open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
abbrev H := QuaternionGroup 2

def rotation : Equiv.Perm (Fin 8) where
  toFun i := (![2,3,1,0,7,6,4,5] : Fin 8 → Fin 8) i
  invFun i := (![3,2,0,1,6,7,5,4] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def reflection : Equiv.Perm (Fin 8) where
  toFun i := (![4,5,6,7,1,0,3,2] : Fin 8 → Fin 8) i
  invFun i := (![5,4,7,6,0,1,2,3] : Fin 8 → Fin 8) i
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def signed : H →* Equiv.Perm (Fin 8) where
  toFun
    | .a i => rotation ^ i.val
    | .xa i => reflection * rotation ^ i.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def blocks : H →* Equiv.Perm (Fin 4) where
  toFun h :=
    { toFun := fun i => ⟨(signed h ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      invFun := fun i => ⟨(signed h⁻¹ ⟨2*i.val,by omega⟩).val / 2,by omega⟩
      left_inv := by revert h; decide +kernel
      right_inv := by revert h; decide +kernel }
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def signs (h : H) (i : Fin 4) : ZMod 3 :=
  if (signed h ⟨2*(blocks h⁻¹ i).val,by omega⟩).val % 2=0 then 1 else 2

theorem signs_one : ∀ i, signs 1 i=1 := by decide +kernel
theorem signs_mul : ∀ g h i, signs (g*h) i=signs g i*signs h (blocks g⁻¹ i) := by
  decide +kernel
abbrev Model := TernaryMonomialCocycle.Model blocks signs signs_one signs_mul

def gauge : Fin 4 → ZMod 3 := ![0,0,0,0]
def points : Fin 4 × ZMod 3 ≃ Fin 12 where
  toFun p := ⟨p.1.val+4*(p.2+gauge p.1).val,by have := (p.2+gauge p.1).val_lt; omega⟩
  invFun x := (⟨x.val%4,by omega⟩,((x.val / 4 : ℕ) : ZMod 3)-gauge ⟨x.val%4,by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel


def sourceH : Fin 4 → H := ![1,QuaternionGroup.a 2,QuaternionGroup.a 1,QuaternionGroup.xa 0]
def offsets : Fin 4 → Fin 4 → ZMod 3 := ![![0,0,0,1],![1,2,0,1],![0,2,1,2],![2,0,1,1]]
def lifts (j : Fin 4) : Model :=
  ⟨Multiplicative.ofAdd (fun i => offsets j i + signs (sourceH j) i *
    gauge (blocks (sourceH j)⁻¹ i)-gauge i), sourceH j⟩
theorem binding : ∀ j,
    TwelvePointRemainingStructuralTernarySplitJointData.literalAction
      blocks signs signs_one signs_mul points (lifts j)=row174Generators j := by
  intro j
  apply Equiv.ext
  revert j
  decide +kernel

def sectionWords : Fin 8 → List (Fin 4) := ![[],[1],[2],[1,2],[3],[1,3],[3,2],[2,3]]
def coefficients : Fin 8 → Fin 4 → ℕ := ![![0,0,0,0],![1,0,1,2],![2,1,1,0],![2,2,0,2],![1,1,0,1],![0,2,1,1],![0,1,2,2],![1,2,2,0]]
def word (w : List (Fin 4)) : Model := (w.map lifts).prod
def basis0 : Model := word [] * lifts 0 * (word [])⁻¹
def basis1 : Model := word [2] * lifts 0 * (word [2])⁻¹
def basis2 : Model := word [3] * lifts 0 * (word [3])⁻¹
def basis3 : Model := word [3,2] * lifts 0 * (word [3,2])⁻¹
theorem complement_identity (h : H) :
    (basis0 ^ coefficients (signed h 0) 0 * basis1 ^ coefficients (signed h 0) 1 * basis2 ^ coefficients (signed h 0) 2 * basis3 ^ coefficients (signed h 0) 3)⁻¹ * word (sectionWords (signed h 0)) = (inr h : Model) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    revert h i
    decide +kernel
  · revert h
    decide +kernel

theorem word_mem (w : List (Fin 4)) : word w ∈ Subgroup.closure (Set.range lifts) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Subgroup.subset_closure (Set.mem_range_self j)

theorem complement_mem (h : H) : (inr h : Model) ∈ Subgroup.closure (Set.range lifts) := by
  let D := Subgroup.closure (Set.range lifts)
  have hg (j : Fin 4) : lifts j ∈ D := Subgroup.subset_closure (Set.mem_range_self j)

  have hb0 : basis0 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem []) (hg 0)) (D.inv_mem (word_mem []))
  have hb1 : basis1 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [2]) (hg 0)) (D.inv_mem (word_mem [2]))
  have hb2 : basis2 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [3]) (hg 0)) (D.inv_mem (word_mem [3]))
  have hb3 : basis3 ∈ D :=
    D.mul_mem (D.mul_mem (word_mem [3,2]) (hg 0)) (D.inv_mem (word_mem [3,2]))
  rw [← complement_identity h]
  exact D.mul_mem (D.inv_mem (D.mul_mem (D.mul_mem (D.mul_mem (D.pow_mem hb0 _) (D.pow_mem hb1 _)) (D.pow_mem hb2 _)) (D.pow_mem hb3 _))) (word_mem _)
theorem block_transitive : ∀ i : Fin 4, ∃ h : H, blocks h 0=i := by decide +kernel
theorem normal_tuples (L : Subgroup H) (hL : L.Normal) :
    ∃ x : Fin 2 → H, Subgroup.normalClosure (Set.range x)=L := by
  exact QuaternionEightNormalGenerators.normal_generating_pairs L hL
def dataAtTwo : DegreeTwoTwelveFlexibleProfiles.Data row174Interface :=
  TwelvePointRemainingStructuralTernarySplitJointData.jointDataAtTwo
    blocks signs signs_one signs_mul points lifts row174Generators binding complement_mem
    (QuaternionEightNormalGenerators.coprime_three) 0 block_transitive normal_tuples
    row174Interface rfl PrimitiveAffineDegreeTwoTwelveTernaryKleinNaturalFamily.row174Natural
end SymmetricSubgroupAsymptotics.TwelvePointRemainingStructuralRow174TernaryPilot
end

end
