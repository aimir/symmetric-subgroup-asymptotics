import SymmetricSubgroupAsymptotics.Primitive.Affine.RowOriginalQuartetFrame
import SymmetricSubgroupAsymptotics.Primitive.Affine.TwoAxisAbelianizationCover
import SymmetricSubgroupAsymptotics.Primitive.Affine.NoTernaryQuotientFourthPowerWords
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwoTwelve.PrimitiveAffineDegreeTwoTwelvePairFiniteCatalogueRowsTo
section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row27OriginalAbelianAxes
open Row27OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private theorem square_identity : original 0=(original 3)^2 := by
  apply Subtype.ext
  decide +kernel
private theorem commutator_identity : original 2=(DerivedGeneratorWord.comm 1 3).eval original := by
  apply Subtype.ext
  decide +kernel
 theorem generator_axes (i : Fin 4) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 1) ⊔ TwoAxisAbelianizationCover.Right (original 3) := by
  fin_cases i
  · change TwoAxisAbelianizationCover.q (original 0)∈_
    rw [square_identity,map_pow]
    exact Subgroup.mem_sup_right ((TwoAxisAbelianizationCover.Right (original 3)).pow_mem
      (Subgroup.mem_zpowers _) 2)
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · change TwoAxisAbelianizationCover.q (original 2)∈_
    have hk : TwoAxisAbelianizationCover.q (original 2)=1 := by
      rw [commutator_identity]
      exact (QuotientGroup.eq_one_iff _).mpr
        ((DerivedGeneratorWord.comm (1 : Fin 4) 3).eval_mem_commutator original)
    rw [hk]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
 def cover := TwoAxisAbelianizationCover.cover (original 1) (original 3)
 theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 1) (original 3) original
    (closureGenerators_full _) generator_axes
end SymmetricSubgroupAsymptotics.Row27OriginalAbelianAxes

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row62OriginalAbelianAxes
open Row62OriginalQuartetFrame
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def d : DerivedGeneratorWord (Fin 3) := .comm 0 1
private def cd : DerivedGeneratorWord (Fin 3) := .conj 1 d
private def derived : Fin 2 → DerivedGeneratorWord (Fin 3) :=
  ![.mul (.mul d d) (.mul cd (.mul cd cd)),.comm 2 1]
private theorem identities (i : Fin 2) :
    original (i.castLE (by decide : 2≤3))=(derived i).eval original := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 3)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)
theorem generator_axes (i : Fin 3) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 2) ⊔ TwoAxisAbelianizationCover.Right (original 2) := by
  let q : Row62Top →* Row62Top ⧸ commutator Row62Top := TwoAxisAbelianizationCover.q
  have h (j : Fin 2) : q (original (j.castLE (by decide : 2≤3)))=1 :=
    (congrArg q (identities j)).trans (killed _)
  fin_cases i
  · change q (original 0)∈_
    have hi := h 0
    change q (original 0)=1 at hi
    rw [hi]
    exact Subgroup.one_mem _
  · change q (original 1)∈_
    have hi := h 1
    change q (original 1)=1 at hi
    rw [hi]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 2) (original 2)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 2) (original 2) original
    (closureGenerators_full _) generator_axes
end SymmetricSubgroupAsymptotics.Row62OriginalAbelianAxes

end

end

section

/-! Literal short identities verified in the original row160 alphabet.
The kernel, derived subgroup and normal denominators are not replaced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row160OriginalAbelianAxes
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def original : Fin 4 → row160Interface.top := closureGenerators row160Generators
private def difference (w : DerivedGeneratorWord (Fin 4)) : DerivedGeneratorWord (Fin 4) :=
  .mul (.conj 1 w) w
def derived : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![difference (difference (.comm 0 1)),
    .mul (.conj 1 (difference (difference (.comm 0 1)))) (.mul (.comm 1 2) (.comm 1 2)),
    .one,.one]
private def correction (i : Fin 4) : row160Interface.top :=
  if i=2 then original 2 else if i=3 then original 3 else 1
private theorem identities (i : Fin 4) : original i=(derived i).eval original*correction i := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 4)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)

theorem generator_axes (i : Fin 4) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 2) ⊔ TwoAxisAbelianizationCover.Right (original 3) := by
  let q : row160Interface.top →* row160Interface.top ⧸ commutator row160Interface.top :=
    TwoAxisAbelianizationCover.q
  have h : q (original i)=q (correction i) := by
    calc
      q (original i)=q ((derived i).eval original*correction i) := congrArg q (identities i)
      _=q (correction i) := by rw [q.map_mul,killed,one_mul]
  change q (original i)∈_
  rw [h]
  fin_cases i
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q (original 2)∈_
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · change q (original 3)∈_
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 2) (original 3)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 2) (original 3) original
    (closureGenerators_full _) generator_axes
private def fourthWords : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![.one,derived 1,.one,.one]
theorem noTernary : NoTernaryQuotient row160Interface.top :=
  NoTernaryQuotientFourthPowerWords.of_generators original (closureGenerators_full _)
    fourthWords (by intro i; apply Subtype.ext; revert i; decide +kernel)
end SymmetricSubgroupAsymptotics.Row160OriginalAbelianAxes

end

end

section

/-! Literal short identities verified in the original row161 alphabet.
The kernel, derived subgroup and normal denominators are not replaced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row161OriginalAbelianAxes
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def original : Fin 4 → row161Interface.top := closureGenerators row161Generators
private def difference (w : DerivedGeneratorWord (Fin 4)) : DerivedGeneratorWord (Fin 4) :=
  .mul (.conj 1 w) w
def derived : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![difference (difference (.comm 0 1)),
    .mul (.conj 1 (difference (difference (.comm 0 1)))) (.mul (.comm 1 2) (.comm 1 2)),
    .one,.one]
private def correction (i : Fin 4) : row161Interface.top :=
  if i=2 then original 2 else if i=3 then original 3 else 1
private theorem identities (i : Fin 4) : original i=(derived i).eval original*correction i := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 4)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)

theorem generator_axes (i : Fin 4) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 2) ⊔ TwoAxisAbelianizationCover.Right (original 3) := by
  let q : row161Interface.top →* row161Interface.top ⧸ commutator row161Interface.top :=
    TwoAxisAbelianizationCover.q
  have h : q (original i)=q (correction i) := by
    calc
      q (original i)=q ((derived i).eval original*correction i) := congrArg q (identities i)
      _=q (correction i) := by rw [q.map_mul,killed,one_mul]
  change q (original i)∈_
  rw [h]
  fin_cases i
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q (original 2)∈_
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · change q (original 3)∈_
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 2) (original 3)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 2) (original 3) original
    (closureGenerators_full _) generator_axes
private def fourthWords : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![.one,derived 1,.one,.one]
theorem noTernary : NoTernaryQuotient row161Interface.top :=
  NoTernaryQuotientFourthPowerWords.of_generators original (closureGenerators_full _)
    fourthWords (by intro i; apply Subtype.ext; revert i; decide +kernel)
end SymmetricSubgroupAsymptotics.Row161OriginalAbelianAxes

end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row163OriginalAbelianAxes
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def original := closureGenerators row163Generators
private def difference (w : DerivedGeneratorWord (Fin 5)) : DerivedGeneratorWord (Fin 5) :=
  .mul (.conj 2 w) w
private def active (i : Fin 5) : DerivedGeneratorWord (Fin 5) :=
  difference (difference (.comm 2 i))
def derived : Fin 5 → DerivedGeneratorWord (Fin 5) :=
  ![active 0,active 1,.mul (.comm 2 3) (.comm 2 3),.one,.one]
private theorem identities (i : Fin 3) : original (i.castLE (by decide : 3≤5))=(derived (i.castLE (by decide : 3≤5))).eval original := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 5)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)

theorem generator_axes (i : Fin 5) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 3) ⊔ TwoAxisAbelianizationCover.Right (original 4) := by
  let q : row163Interface.top →* row163Interface.top ⧸ commutator row163Interface.top :=
    TwoAxisAbelianizationCover.q
  have h (j : Fin 3) : q (original (j.castLE (by decide : 3≤5)))=1 := (congrArg q (identities j)).trans (killed _)
  fin_cases i
  · change q (original 0)∈_
    have hi := h 0
    change q (original 0)=1 at hi
    rw [hi]
    exact Subgroup.one_mem _
  · change q (original 1)∈_
    have hi := h 1
    change q (original 1)=1 at hi
    rw [hi]
    exact Subgroup.one_mem _
  · change q (original 2)∈_
    have hi := h 2
    change q (original 2)=1 at hi
    rw [hi]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 3) (original 4)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 3) (original 4) original
    (closureGenerators_full _) generator_axes

private def fourthWords : Fin 5 → DerivedGeneratorWord (Fin 5) :=
  ![.one,.one,.mul (.comm 2 3) (.comm 2 3),.one,.one]
theorem noTernary : NoTernaryQuotient row163Interface.top :=
  NoTernaryQuotientFourthPowerWords.of_generators original (closureGenerators_full _)
    fourthWords (by intro i; apply Subtype.ext; revert i; decide +kernel)
end SymmetricSubgroupAsymptotics.Row163OriginalAbelianAxes

end

end

section

/-! Literal short identities selected in the original row202 alphabet.
The kernel, derived subgroup and normal denominators are not replaced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row202OriginalAbelianAxes
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def original : Fin 6 → row202Interface.top := closureGenerators row202Generators
private def normTwo (j : Fin 6) (w : DerivedGeneratorWord (Fin 6)) : DerivedGeneratorWord (Fin 6) :=
  .mul (.mul .one w) (.conj j w)
private def normThree (j : Fin 6) (w : DerivedGeneratorWord (Fin 6)) : DerivedGeneratorWord (Fin 6) :=
  .mul (normTwo j w) (.conj j (.conj j w))
private def normFour (j : Fin 6) (w : DerivedGeneratorWord (Fin 6)) : DerivedGeneratorWord (Fin 6) :=
  .mul (normThree j w) (.conj j (.conj j (.conj j w)))
def derived : Fin 6 → DerivedGeneratorWord (Fin 6) :=
  ![normThree 3 (.comm 0 2),normTwo 2 (.comm 0 2),.one,
    .inv (normFour 3 (.comm 2 5)),normThree 4 (.comm 2 5),.one]
private def correction (i : Fin 6) : row202Interface.top :=
  if i=2 then original 2 else if i=5 then original 5 else 1
private theorem identities (i : Fin 6) : original i=(derived i).eval original*correction i := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 6)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)

theorem generator_axes (i : Fin 6) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 2) ⊔ TwoAxisAbelianizationCover.Right (original 5) := by
  let q : row202Interface.top →* row202Interface.top ⧸ commutator row202Interface.top :=
    TwoAxisAbelianizationCover.q
  have h : q (original i)=q (correction i) := by
    calc
      q (original i)=q ((derived i).eval original*correction i) := congrArg q (identities i)
      _=q (correction i) := by rw [q.map_mul,killed,one_mul]
  change q (original i)∈_
  rw [h]
  fin_cases i
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q (original 2)∈_
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q (original 5)∈_
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 2) (original 5)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 2) (original 5) original
    (closureGenerators_full _) generator_axes
private def fourthWords : Fin 6 → DerivedGeneratorWord (Fin 6) :=
  ![.one,.one,.inv (.mul .one (.comm 2 4)),derived 3,.one,.one]
theorem noTernary : NoTernaryQuotient row202Interface.top :=
  NoTernaryQuotientFourthPowerWords.of_generators original (closureGenerators_full _)
    fourthWords (by intro i; apply Subtype.ext; revert i; decide +kernel)
end SymmetricSubgroupAsymptotics.Row202OriginalAbelianAxes

end

end

section

/-! Literal short identities verified in the original row203 alphabet.
The kernel, derived subgroup and normal denominators are not replaced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Row203OriginalAbelianAxes
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoTwelvePairFiniteCatalogue
private def original : Fin 4 → row203Interface.top := closureGenerators row203Generators
private def difference (w : DerivedGeneratorWord (Fin 4)) : DerivedGeneratorWord (Fin 4) :=
  .mul (.conj 1 w) w
def derived : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![difference (difference (.comm 0 1)),.mul (.comm 1 2) (.comm 1 2),.one,.one]
private def correction (i : Fin 4) : row203Interface.top :=
  if i=2 then original 2 else if i=3 then original 3 else 1
private theorem identities (i : Fin 4) : original i=(derived i).eval original*correction i := by
  apply Subtype.ext
  revert i
  decide +kernel
private theorem killed (w : DerivedGeneratorWord (Fin 4)) :
    TwoAxisAbelianizationCover.q (w.eval original)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (w.eval_mem_commutator original)

theorem generator_axes (i : Fin 4) : TwoAxisAbelianizationCover.q (original i)∈
    TwoAxisAbelianizationCover.Left (original 2) ⊔ TwoAxisAbelianizationCover.Right (original 3) := by
  let q : row203Interface.top →* row203Interface.top ⧸ commutator row203Interface.top :=
    TwoAxisAbelianizationCover.q
  have h : q (original i)=q (correction i) := by
    calc
      q (original i)=q ((derived i).eval original*correction i) := congrArg q (identities i)
      _=q (correction i) := by rw [q.map_mul,killed,one_mul]
  change q (original i)∈_
  rw [h]
  fin_cases i
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q 1∈_
    rw [q.map_one]
    exact Subgroup.one_mem _
  · change q (original 2)∈_
    exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · change q (original 3)∈_
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
def cover := TwoAxisAbelianizationCover.cover (original 2) (original 3)
theorem cover_surjective : Function.Surjective cover :=
  TwoAxisAbelianizationCover.cover_surjective (original 2) (original 3) original
    (closureGenerators_full _) generator_axes
private def fourthWords : Fin 4 → DerivedGeneratorWord (Fin 4) :=
  ![.one,derived 1,.one,.one]
theorem noTernary : NoTernaryQuotient row203Interface.top :=
  NoTernaryQuotientFourthPowerWords.of_generators original (closureGenerators_full _)
    fourthWords (by intro i; apply Subtype.ext; revert i; decide +kernel)
end SymmetricSubgroupAsymptotics.Row203OriginalAbelianAxes

end

end
