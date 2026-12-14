import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Thompson.ThAvoidingClassification
import SymmetricSubgroupAsymptotics.Capacity.CharacterLiteratureProvedBinary
import SymmetricSubgroupAsymptotics.GroupTheory.SmallDegreeLocalBounds

/-! The class bound of Garonzi and Maróti, `k(G) ≤ 5 ^ ((n - 1) / 3)` for every permutation group `G` of degree `n ≥ 4`, from the
classification of finite simple groups and the class bounds for single simple groups. The bounds in `AllData` are proved in other
modules. They are an argument here only so that this module does not import them all. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.GaronziMarotiAssembly
open StrongClassBoundPrimitiveReduction PrimitiveNonaffineBudget PrimitiveBudgetAssembly CFSGReduction
open CFSGCatalogueWithNativeGTwoFFour

/-- The class bounds for the groups that `PrimitiveBudgetAssembly.model_data` does not cover. -/
structure AllData : Prop where
  tits : Data .tits
  m22Old : Data (.sporadic .m22)
  m23Old : Data (.sporadic .m23)
  m24Old : Data (.sporadic .m24)
  j1Old : Data (.sporadic .j1)
  j2Old : Data (.sporadic .j2)
  j3Old : Data (.sporadic .j3)
  j4Old : Data (.sporadic .j4)
  co1Old : Data (.sporadic .co1)
  co2Old : Data (.sporadic .co2)
  co3Old : Data (.sporadic .co3)
  fi22Old : Data (.sporadic .fi22)
  fi23Old : Data (.sporadic .fi23)
  fi24PrimeOld : Data (.sporadic .fi24Prime)
  hsOld : Data (.sporadic .hs)
  mclOld : Data (.sporadic .mcl)
  heOld : Data (.sporadic .he)
  ruOld : Data (.sporadic .ru)
  suzOld : Data (.sporadic .suz)
  onanOld : Data (.sporadic .onan)
  hnOld : Data (.sporadic .hn)
  lyOld : Data (.sporadic .ly)
  babyMonsterOld : Data (.sporadic .babyMonster)
  monster : ∀ [Finite (Model (.inl (.inr ())))] [IsSimpleGroup (Model (.inl (.inr ())))],
    ¬IsMulCommutative (Model (.inl (.inr ()))) → BoundedData (Model (.inl (.inr ())))
  finite : ∀ (j : CFSGNativeFiniteSporadicData.Index) [Finite (Model (.inr (.finite j)))] [IsSimpleGroup (Model (.inr (.finite j)))],
    ¬IsMulCommutative (Model (.inr (.finite j))) → BoundedData (Model (.inr (.finite j)))
  g2 : ∀ q hv [Finite (Model (.inr (.g2 q hv)))] [IsSimpleGroup (Model (.inr (.g2 q hv)))],
    ¬IsMulCommutative (Model (.inr (.g2 q hv))) → SimpleData (Model (.inr (.g2 q hv)))
  f4 : ∀ q hv [Finite (Model (.inr (.f4 q hv)))] [IsSimpleGroup (Model (.inr (.f4 q hv)))],
    ¬IsMulCommutative (Model (.inr (.f4 q hv))) → SimpleData (Model (.inr (.f4 q hv)))

theorem AllData.old (A : AllData) (i : CFSG.Index) (hr : Remaining i) (hm : i ≠ .sporadic .monster) (ht : i ≠ .sporadic .th) :
    Data i := by
  cases i with
  | tits => exact A.tits
  | sporadic s =>
    cases s with
    | m11 => exact hr.elim
    | m12 => exact hr.elim
    | th => exact (ht rfl).elim
    | monster => exact (hm rfl).elim
    | m22 => exact A.m22Old
    | m23 => exact A.m23Old
    | m24 => exact A.m24Old
    | j1 => exact A.j1Old
    | j2 => exact A.j2Old
    | j3 => exact A.j3Old
    | j4 => exact A.j4Old
    | co1 => exact A.co1Old
    | co2 => exact A.co2Old
    | co3 => exact A.co3Old
    | fi22 => exact A.fi22Old
    | fi23 => exact A.fi23Old
    | fi24Prime => exact A.fi24PrimeOld
    | hs => exact A.hsOld
    | mcl => exact A.mclOld
    | he => exact A.heOld
    | ru => exact A.ruOld
    | suz => exact A.suzOld
    | onan => exact A.onanOld
    | hn => exact A.hnOld
    | ly => exact A.lyOld
    | babyMonster => exact A.babyMonsterOld
  | _ => exact hr.elim

theorem AllData.model (A : AllData) (k : CFSGCatalogueWithNativeGTwoFFour.Index) (hk : ThAvoidingClassification.AvoidsTh k)
    [hf : Finite (Model k)] [hs : IsSimpleGroup (Model k)] (hn : ¬IsMulCommutative (Model k)) :
    SimpleData (Model k) ∨ BoundedData (Model k) := by
  rcases k with (i | _) | j
  · obtain ⟨i, hm⟩ := i
    have hth : i ≠ .sporadic .th := hk ⟨i, hm⟩ rfl
    exact @PrimitiveBudgetAssembly.model_data i hf hs hn fun hr => @AllData.old A i hr hm hth hf hs hn
  · exact Or.inr (@AllData.monster A hf hs hn)
  · cases j with
    | finite j => exact Or.inr (@AllData.finite A j hf hs hn)
    | g2 q hv => exact Or.inl (@AllData.g2 A q hv hf hs hn)
    | f4 q hv => exact Or.inl (@AllData.f4 A q hv hf hs hn)

theorem simple_data (hCFSG : TauCeti.ClassificationStatement.{0}) (A : AllData) (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hn : ¬IsMulCommutative S) : SimpleData S ∨ BoundedData S := by
  obtain ⟨i, ⟨e⟩⟩ := hCFSG S
  have : Finite i.Group := Finite.of_equiv S e.toEquiv
  have : IsSimpleGroup i.Group := e.symm.isSimpleGroup
  have hi : ¬IsMulCommutative i.Group := fun h => hn ((isMulCommutative_congr e).mpr h)
  obtain ⟨W, hW⟩ := ThAvoidingClassification.witness i hi
  have : Finite (Model W.index) := Finite.of_equiv _ W.equiv.toEquiv
  have : IsSimpleGroup (Model W.index) := W.equiv.symm.isSimpleGroup
  have h := A.model W.index hW fun h => hi ((isMulCommutative_congr W.equiv).mpr h)
  exact h.imp (SimpleData.congr (e.trans W.equiv)) (BoundedData.congr (e.trans W.equiv))

/-- `8 k(G) ^ 3 ≤ 5 ^ n` for every permutation group of degree `n ≥ 5`. -/
theorem faithfulStrong (hCFSG : TauCeti.ClassificationStatement.{0}) (A : AllData) (n : ℕ) (hn : 5 ≤ n) :
    StrongClassBoundSteps.FaithfulStrong n :=
  faithfulStrong_of_primitiveBudget (primitiveBudget fun S _ _ _ => simple_data hCFSG A S) n (by omega)

theorem rpow_bound {b k : ℕ} (hb : 4 ≤ b) (h : k ^ 3 ≤ 5 ^ (b - 1)) : (k : ℝ) ≤ (5 : ℝ) ^ (((b : ℝ) - 1) / 3) := by
  have h1 : (k : ℝ) ^ 3 ≤ ((5 : ℝ) ^ (((b : ℝ) - 1) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast ((5 : ℝ) ^ (((b : ℝ) - 1) / 3)) 3, ← Real.rpow_mul (by norm_num),
      show ((b : ℝ) - 1) / 3 * ((3 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (show 1 ≤ b by omega)]; ring,
      Real.rpow_natCast]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) h1

/-- The theorem of Garonzi and Maróti, from the classification of finite simple groups. -/
theorem garonziMaroti (hCFSG : TauCeti.ClassificationStatement.{0}) (A : AllData) : GaronziMarotiConjugacyClassBound := by
  intro b hb J
  apply rpow_bound hb
  rcases hb.eq_or_lt with rfl | hb5
  · exact Nat.pow_le_pow_left (FourPointPermutationClassBound.faithful_action_class_card_le_five J (Fin 4) (Nat.card_fin 4)) 3
  · have h := (faithfulStrong hCFSG A b hb5 J (Fin b) (Nat.card_fin b)).2.2.2.2 hb5
    have h5 : 5 ^ b = 5 * 5 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

/-- The remaining literature input of the main theorem. -/
theorem publishedInputs (hCFSG : TauCeti.ClassificationStatement.{0}) (A : AllData) : PreE7CharacterPublishedInputs :=
  ⟨garonziMaroti hCFSG A⟩

end SymmetricSubgroupAsymptotics.GaronziMarotiAssembly
