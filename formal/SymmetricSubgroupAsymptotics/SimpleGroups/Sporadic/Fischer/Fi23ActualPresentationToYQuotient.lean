/- Apache-2.0 upstream inputs pinned AxiomMath/CFSG69cb972, TauCeti6e0c6.
Every finite check below is relation WORD membership, never matrix or group enumeration. -/
import CFSG.Sporadic.Recognition.Fi23MultiplierQ432
import CFSG.Sporadic.Bridge.Common
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyThree
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23LiteralYWordConjugacy
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23LiteralSpiderSwap
import Mathlib.GroupTheory.Subgroup.Simple
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23ActualPresentationToYQuotient
open CFSG.YGroups CFSG.Sporadic.Bridge CFSG.Sporadic.Recognition.YCover
open CFSG.Sporadic.Recognition.Fi23Multiplier
open CFSG.Certificates.CosetEnumeration
local notation "P" => TauCeti.Sporadic.fi23Presentation
local notation "y" => yGen 4 3 2

def oldIndex (i : ℕ) : ℕ := [7,6,5,0,1,2,3,8,9,4].getD i 0
def tcIndex (i : ℕ) : ℕ := [3,4,5,6,9,2,1,0,7,8].getD i 0
def unsigned (w : List (ℕ × Bool)) : List ℕ := w.map (fun c => oldIndex c.1)
def swappedSpider : List ℕ := (List.replicate 10 [0,5,6,0,1,2,0,8,9]).flatten
def ninthWord : List ℕ := (List.replicate 9 [7,6,5,0,1,2,8]).flatten

theorem relator_word_cover : ∀ w ∈ (P).relatorLetters,
    (∀ c ∈ w, c.2 = true) ∧
    (unsigned w ∈ yRels 4 3 2 ∨ (unsigned w).reverse ∈ yRels 4 3 2 ∨
      unsigned w = swappedSpider ∨ unsigned w = ninthWord) := by
  rw [TauCeti.Sporadic.fi23Presentation_relatorLetters]
  decide +kernel

private theorem eval_replicate (g : ℕ → YGroup 4 3 2) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']
private theorem eval_reverse (w : List ℕ) : evalWord y w.reverse=(evalWord y w)⁻¹ := by
  induction w with
  | nil => simp [evalWord]
  | cons c w ih =>
    rw [List.reverse_cons,evalWord_append,ih]
    simp only [evalWord_cons,evalWord_nil,mul_one,mul_inv_rev,yGen_inv]

private theorem swappedSpider_one : evalWord y swappedSpider=1 := by
  rw [swappedSpider,eval_replicate]
  simpa only [evalWord_cons,evalWord_nil,mul_one,
    Fi23LiteralSpiderSwap.blk1,Fi23LiteralSpiderSwap.blk2,Fi23LiteralSpiderSwap.blk3,mul_assoc]
    using Fi23LiteralSpiderSwap.spider_swap

private theorem quotient_ninth_one : quotMk F432Alt (evalWord y ninthWord)=1 := by
  have hconj := Fi23LiteralYWordConjugacy.word_conjugacy
  have hp :
      Fi23LiteralYWordConjugacy.conjugator⁻¹ *
        (y 7*y 6*y 5*y 0*y 1*y 2*y 8)^9 *
        Fi23LiteralYWordConjugacy.conjugator = F432Alt := by
    have hh := congrArg (fun z : YGroup 4 3 2 => z^9) hconj
    have he (z : YGroup 4 3 2) :
        (Fi23LiteralYWordConjugacy.conjugator⁻¹*z*Fi23LiteralYWordConjugacy.conjugator)^9 =
        Fi23LiteralYWordConjugacy.conjugator⁻¹*z^9*Fi23LiteralYWordConjugacy.conjugator := by
      simpa only [inv_inv] using
        (conj_pow (a:=Fi23LiteralYWordConjugacy.conjugator⁻¹) (b:=z) (i:=9))
    rw [he] at hh
    exact hh
  have hm := congrArg (quotMk F432Alt) hp
  rw [map_mul,map_mul,map_inv,quotMk_self] at hm
  have he : quotMk F432Alt ((y 7*y 6*y 5*y 0*y 1*y 2*y 8)^9)=1 := by
    apply (MulAut.conj ((quotMk F432Alt) Fi23LiteralYWordConjugacy.conjugator)⁻¹).injective
    simpa only [MulAut.conj_apply,inv_inv,map_one] using hm
  simpa only [ninthWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one,mul_assoc] using he

def img (i : ℕ) : R432 := quotMk F432Alt (y (oldIndex i))

theorem relators_eval : ∀ w ∈ (P).relatorLetters, wordProd img w=1 := by
  intro w hw
  obtain ⟨hs,hcover⟩ := relator_word_cover w hw
  have hword : wordProd img w=quotMk F432Alt (evalWord y (unsigned w)) := by
    simp only [wordProd,evalWord,unsigned,map_list_prod,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro c hc
    simp only [hs c hc, ↓reduceIte,img,Function.comp_apply]
  rw [hword]
  rcases hcover with h|h|h|h
  · rw [evalWord_yGen_of_mem h,map_one]
  · have hh := evalWord_yGen_of_mem h
    rw [eval_reverse] at hh
    have he : evalWord y (unsigned w)=1 := inv_eq_one.mp hh
    rw [he,map_one]
  · rw [h,swappedSpider_one,map_one]
  · rw [h]; exact quotient_ninth_one

def toQuotient : (P).Group →* R432 := presHom P img relators_eval

theorem toQuotient_generator (i : ℕ) (hi : i < 10) :
    toQuotient (presGen P i)=img i := by
  apply presHom_presGen
  simpa only [TauCeti.GroupPresentation.generatorCount,
    TauCeti.Sporadic.fi23Presentation_generatorNames,List.length_cons,List.length_nil] using hi

theorem toQuotient_surjective : Function.Surjective toQuotient := by
  have hi : ∀ j < 10, tcIndex j < 10 ∧ oldIndex (tcIndex j)=j := by decide +kernel
  have hraw : ∀ g : YGroup 4 3 2, quotMk F432Alt g ∈ toQuotient.range := by
    have hcl : Subgroup.closure (y '' Set.Iio 10) ≤ toQuotient.range.comap (quotMk F432Alt) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,hj,rfl⟩
      obtain ⟨hjt,he⟩ := hi j hj
      refine ⟨presGen P (tcIndex j), ?_⟩
      rw [toQuotient_generator _ hjt,img,he]
    have htop : Subgroup.closure (y '' Set.Iio 10)=⊤ := closure_yGen 4 3 2
    intro g
    exact hcl (htop ▸ Subgroup.mem_top g)
  intro z
  obtain ⟨g,rfl⟩ := quotMk_surjective F432Alt z
  exact hraw g

/-- Simplicity is inherited from the SAME classified source, never OLD Fi23. -/
def equiv [IsSimpleGroup (P).Group] : (P).Group ≃* R432 := by
  have hc : 1 < Nat.card R432 := by rw [card_R432]; decide
  letI : Finite R432 := Nat.finite_of_card_ne_zero (by omega)
  have hn : Nontrivial R432 := Finite.one_lt_card_iff_nontrivial.mp hc
  letI := hn
  have hinj : Function.Injective toQuotient := by
    rcases (inferInstance : toQuotient.ker.Normal).eq_bot_or_eq_top with h|h
    · exact toQuotient.ker_eq_bot_iff.mp h
    · have hz : toQuotient=1 := MonoidHom.ker_eq_top_iff.mp h
      obtain ⟨z,hz1⟩ := exists_ne (1:R432)
      obtain ⟨x,rfl⟩ := toQuotient_surjective z
      exact (hz1 (by rw [hz]; rfl)).elim
  exact MulEquiv.ofBijective toQuotient ⟨hinj,toQuotient_surjective⟩
end SymmetricSubgroupAsymptotics.Fi23ActualPresentationToYQuotient
