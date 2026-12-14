import TauCeti.Algebra.Lie.Weights.Chevalley.System
import TauCeti.Algebra.Lie.Weights.Root.String
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoRootStrings

/-! A genuine target coefficient theorem for the ORIGINAL norm-two parent
roots. Any actual root-pairing equivalence to a rational Killing root
system carries a root-sum parent to a bracket with INTEGER UNIT coefficient.
The proof transports absence of the opposite root, relates root-system and
Lie-weight strings, and applies the native Chevalley normalization. No
source injectivity, source stability table, or finite matrix census occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNormTwoChevalleyParentUnits
open LieAlgebra LieAlgebra.IsKilling LieModule TauCeti
open CFSGIntegerMatrixPairing CFSGNormTwoRootPairing CFSGNormTwoRootStrings
variable {I L : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (hs : A.transpose=A) (hp : (rationalMatrix A).PosDef)
    [Fintype (Roots A)] [DecidableEq (Roots A)]
    [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsKilling ℚ L] [FiniteDimensional ℚ L]
    {H : LieSubalgebra ℚ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    (e : (rootPairing A hs hp).Equiv (rootSystem H))
    {omega : L≃ₗ⁅ℚ⁆L} {x : Weight ℚ H L→L} (hx : IsChevalleySystem omega x)

include hx in
theorem parent_bracket_unit (i j k : Roots A)
    (hk : (rootPairing A hs hp).root k=
      (rootPairing A hs hp).root i+(rootPairing A hs hp).root j) :
    ∃epsilon : ℤ,(epsilon=1 ∨ epsilon= -1) ∧
      ⁅x (e.indexEquiv i).val,x (e.indexEquiv j).val⁆=
        epsilon • x (e.indexEquiv k).val := by
  let P := rootPairing A hs hp
  let Q := rootSystem H
  have er (a : Roots A) : e.weightEquiv (P.root a)=Q.root (e.indexEquiv a) := by
    simpa only [RootPairing.Equiv.weightEquiv_apply] using
      RootPairing.Hom.root_weightMap_apply P Q a e.toHom
  have hsum : Q.root (e.indexEquiv k)=Q.root (e.indexEquiv i)+Q.root (e.indexEquiv j) := by
    rw [←er,←er,←er,←map_add]
    exact congrArg e.weightEquiv hk
  have hnsub : Q.root (e.indexEquiv j)-Q.root (e.indexEquiv i)∉Set.range Q.root := by
    rintro ⟨l,hl⟩
    let l0 : Roots A:=e.indexEquiv.symm l
    have hl0 : P.root l0=P.root j-P.root i := by
      apply e.weightEquiv.injective
      simp only [map_sub,er,l0,Equiv.apply_symm_apply]
      exact hl
    have ha := pairing_of_root_add A hs hp hk
    have hb := pairing_of_root_sub A hs hp hl0
    omega
  have hbot : Q.chainBotCoeff (e.indexEquiv i) (e.indexEquiv j)=0 :=
    Q.chainBotCoeff_eq_zero_iff.mpr (Or.inr hnsub)
  have hlin : LinearIndependent ℚ ![Q.root (e.indexEquiv i),Q.root (e.indexEquiv j)] :=
    Q.linearIndependent_of_add_mem_range_root' ⟨e.indexEquiv k,hsum⟩
  have hlinWeight : LinearIndependent ℚ
      ![((e.indexEquiv i).val : Module.Dual ℚ H),((e.indexEquiv j).val : Module.Dual ℚ H)] := by
    simpa only [Q,rootSystem_root_apply] using hlin
  have hbotWeight : chainBotCoeff (e.indexEquiv i).val (e.indexEquiv j).val=0 := by
    have h := (TauCeti.rootSystem_chainCoeffs_eq hlinWeight).2
    rw [←h]
    exact hbot
  have hi : (e.indexEquiv i).val.IsNonZero := by
    exact LieSubalgebra.isNonZero_coe_root (e.indexEquiv i)
  have hj : (e.indexEquiv j).val.IsNonZero := by
    exact LieSubalgebra.isNonZero_coe_root (e.indexEquiv j)
  have hk0 : (e.indexEquiv k).val.IsNonZero := by
    exact LieSubalgebra.isNonZero_coe_root (e.indexEquiv k)
  have hweightSum : ((e.indexEquiv k).val : H→ℚ)=
      ((e.indexEquiv i).val : H→ℚ)+(e.indexEquiv j).val := by
    funext z
    have h := congrArg (fun f : Module.Dual ℚ H=>f z) hsum
    simpa only [Q,rootSystem_root_apply,LinearMap.add_apply,Weight.toLinear_apply,Pi.add_apply] using h
  have hN := TauCeti.IsChevalleySystem.structureConstant_eq_natCast_or_eq_neg_natCast hx
    (e.indexEquiv i).val (e.indexEquiv j).val (e.indexEquiv k).val hi hj hk0 hweightSum
  have hlie := TauCeti.IsSl2System.lie_eq_structureConstant_smul hx.toIsSl2System
    (e.indexEquiv i).val (e.indexEquiv j).val (e.indexEquiv k).val hk0 hweightSum
  rcases hN with hN | hN
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [hN, hbotWeight, zero_add, Nat.cast_one, one_smul, one_zsmul] using hlie
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simpa only [hN, hbotWeight, zero_add, Nat.cast_one, neg_one_smul, neg_one_zsmul] using hlie

end SymmetricSubgroupAsymptotics.TauCetiNormTwoChevalleyParentUnits
