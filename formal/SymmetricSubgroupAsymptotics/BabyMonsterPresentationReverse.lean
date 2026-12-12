import CFSG.Sporadic.Bridge.BPresentation
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! Literal reverse presentation only. No BSurj, BOrder, native matrix
generation, order comparison, or simplicity theorem is imported. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BabyMonsterPresentationReverse
open CFSG.YGroups CFSG.Certificates.CosetEnumeration TauCeti
open CFSG.Sporadic.Bridge
namespace BP
abbrev P := TauCeti.Sporadic.BabyMonster.presentation
abbrev q : U433 →* B433 := QuotientGroup.mk' _
abbrev idx := CFSG.Sporadic.Bridge.B.tcIndex

theorem idx_spec : ∀ i : Fin 11, idx i < 11 ∧ idx (idx i) = i := by decide +kernel
theorem edge_orientation : ∀ i j : Fin 11, i.val < j.val →
    (j.val,i.val) ∉ yEdges 4 3 3 := by decide +kernel

private theorem eval_replicate {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten = evalWord g w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']

private theorem pair_pow {s t : ℕ} (hst : s < t) (ht : t < 11) :
    (yGen 4 3 3 s * yGen 4 3 3 t) ^ pairExp 4 3 3 s t = 1 := by
  have hm : pairWord 4 3 3 s t ∈ yRels 4 3 3 := by
    simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter]
    have ht' : t < ngen 4 3 3 := by simpa only [ngen] using ht
    exact Or.inl (Or.inr ⟨s,hst.trans ht',t,⟨ht',by simpa using hst⟩,rfl⟩)
  have h := evalWord_yGen_of_mem hm
  simpa only [pairWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one] using h

private theorem swap_pow {G : Type*} [Group G] {x y : G}
    (hx : x*x=1) (hy : y*y=1) {m : ℕ} (h : (y*x)^m=1) : (x*y)^m=1 := by
  have he : x*y=(y*x)⁻¹ := by
    rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]
  rw [he,inv_pow,h,inv_one]

def exp (i j : Fin 11) : ℕ :=
  if i=j then 1 else if (i.val,j.val)∈yEdges 4 3 3 ∨ (j.val,i.val)∈yEdges 4 3 3 then 3 else 2

theorem numeric_pair (i j : Fin 11) : (yGen 4 3 3 i * yGen 4 3 3 j)^exp i j=1 := by
  by_cases hij : i=j
  · subst j
    simpa only [exp,ite_eq_left rfl,ite_true,pow_one] using yGen_mul_self 4 3 3 i
  have hv : i.val≠j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h|h
  · have hp := pair_pow h j.isLt
    simpa only [exp,ite_eq_right hij,edge_orientation i j h,or_false,pairExp] using hp
  · have hp := pair_pow h i.isLt
    have he : exp i j = pairExp 4 3 3 j i := by
      simp only [exp,ite_eq_right hij,edge_orientation j i h,false_or,pairExp]
    rw [he]
    exact swap_pow (yGen_mul_self 4 3 3 i) (yGen_mul_self 4 3 3 j) hp

theorem coxeter_table : ∀ i j : Fin 11,
    Sporadic.BabyMonster.coxeterMatrix i j =
      exp ⟨idx i,(idx_spec i).1⟩ ⟨idx j,(idx_spec j).1⟩ := by
  simp only [Sporadic.BabyMonster.coxeterMatrix_apply]
  decide +kernel

def gen (i : Fin 11) : B433 := q (yGen 4 3 3 (idx i))

theorem gen_coxeter (i j : Fin 11) :
    (gen i * gen j)^Sporadic.BabyMonster.coxeterMatrix i j=1 := by
  have h := congrArg q (numeric_pair ⟨idx i,(idx_spec i).1⟩ ⟨idx j,(idx_spec j).1⟩)
  simpa only [map_pow,map_mul,map_one,gen,coxeter_table] using h

private theorem commute_of_square {G : Type*} [Group G] {x y : G}
    (hx : x*x=1) (hy : y*y=1) (h : (x*y)^2=1) : Commute x y := by
  have hi : (x*y)⁻¹=x*y := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)
  show x*y=y*x
  calc
    x*y=(x*y)⁻¹ := hi.symm
    _=y⁻¹*x⁻¹ := mul_inv_rev x y
    _=y*x := by rw [inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]

private theorem y_commute (i j : Fin 11) (hij : exp i j=2) :
    Commute (yGen 4 3 3 i) (yGen 4 3 3 j) := by
  apply commute_of_square (yGen_mul_self 4 3 3 i) (yGen_mul_self 4 3 3 j)
  simpa only [hij] using numeric_pair i j

theorem q_F213 : q (F433 2 1 3)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (by simp)
theorem q_F312 : q (F433 3 1 2)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (by simp)

private theorem spider_eval :
    FreeGroup.lift gen Sporadic.BabyMonster.spiderRelator.toFreeGroup=1 := by
  have h := evalWord_yGen_of_mem (p:=4) (q:=3) (r:=3)
    (w:=(List.replicate 10 (spiderWord 4 3)).flatten) (by decide +kernel)
  rw [eval_replicate] at h
  have hq := congrArg q h
  simpa [Sporadic.BabyMonster.spiderRelator_def,Relator.toFreeGroup,gen,idx,
    CFSG.Sporadic.Bridge.B.tcIndex,spiderWord,evalWord,map_mul,map_pow,mul_assoc] using hq

private theorem extra_one_eval :
    FreeGroup.lift gen Sporadic.BabyMonster.extraRelatorOne.toFreeGroup=1 := by
  have c : ∀ i : Fin 11, i.val∈[5,6,7] → ∀ j : Fin 11, j.val∈[1,2] →
      Commute (yGen 4 3 3 i) (yGen 4 3 3 j) := by
    intro i hi j hj
    apply y_commute i j
    have ht : ∀ i j : Fin 11, i.val∈[5,6,7] → j.val∈[1,2] → exp i j=2 := by decide +kernel
    exact ht i j hi hj
  have hc : Commute (yGen 4 3 3 5*yGen 4 3 3 6*yGen 4 3 3 7)
      (yGen 4 3 3 1*yGen 4 3 3 2) :=
    (((c 5 (by simp) 1 (by simp)).mul_left (c 6 (by simp) 1 (by simp))).mul_left
      (c 7 (by simp) 1 (by simp))).mul_right
    (((c 5 (by simp) 2 (by simp)).mul_left (c 6 (by simp) 2 (by simp))).mul_left
      (c 7 (by simp) 2 (by simp)))
  have he : yGen 4 3 3 0*(yGen 4 3 3 1*yGen 4 3 3 2)*
      (yGen 4 3 3 5*yGen 4 3 3 6*yGen 4 3 3 7)*yGen 4 3 3 8 =
      yGen 4 3 3 0*(yGen 4 3 3 5*yGen 4 3 3 6*yGen 4 3 3 7)*
      (yGen 4 3 3 1*yGen 4 3 3 2)*yGen 4 3 3 8 := by
    simpa only [mul_assoc] using congrArg (fun x : U433 => yGen 4 3 3 0*x*yGen 4 3 3 8) hc.symm.eq
  have h := (congrArg (fun x : U433 => q x) (F433_eq_evalWord 2 1 3)).symm.trans q_F213
  simp only [U433.armStart,evalWord_cons,evalWord_nil,mul_one] at h
  simp only [mul_assoc] at he
  rw [←he] at h
  simpa [Sporadic.BabyMonster.extraRelatorOne_def,Relator.toFreeGroup,gen,idx,
    CFSG.Sporadic.Bridge.B.tcIndex,evalWord,map_mul,map_pow,mul_assoc,←he] using h

private theorem extra_two_eval :
    FreeGroup.lift gen Sporadic.BabyMonster.extraRelatorTwo.toFreeGroup=1 := by
  have c : ∀ i : Fin 11, i.val∈[8,9,10] → ∀ j : Fin 11, j.val∈[1,2,5] →
      Commute (yGen 4 3 3 i) (yGen 4 3 3 j) := by
    intro i hi j hj
    apply y_commute i j
    have ht : ∀ i j : Fin 11, i.val∈[8,9,10] → j.val∈[1,2,5] → exp i j=2 := by decide +kernel
    exact ht i j hi hj
  have hc (j : Fin 11) (hj : j.val∈[1,2,5]) :
      Commute (yGen 4 3 3 8*yGen 4 3 3 9*yGen 4 3 3 10) (yGen 4 3 3 j) :=
    ((c 8 (by simp) j hj).mul_left (c 9 (by simp) j hj)).mul_left (c 10 (by simp) j hj)
  have hcomm := ((hc 1 (by simp)).mul_right (hc 2 (by simp))).mul_right (hc 5 (by simp))
  have he := congrArg (fun x : U433 => yGen 4 3 3 0*x) hcomm.symm.eq
  have h := (congrArg (fun x : U433 => q x) (F433_eq_evalWord 3 1 2)).symm.trans q_F312
  simp only [U433.armStart,evalWord_cons,evalWord_nil,mul_one] at h
  simp only [mul_assoc] at he
  change yGen 4 3 3 0 * (yGen 4 3 3 1 * (yGen 4 3 3 2 * (yGen 4 3 3 5 *
      (yGen 4 3 3 8 * (yGen 4 3 3 9 * yGen 4 3 3 10))))) =
    yGen 4 3 3 0 * (yGen 4 3 3 8 * (yGen 4 3 3 9 * (yGen 4 3 3 10 *
      (yGen 4 3 3 1 * (yGen 4 3 3 2 * yGen 4 3 3 5))))) at he
  rw [←he] at h
  simpa [Sporadic.BabyMonster.extraRelatorTwo_def,Relator.toFreeGroup,gen,idx,
    CFSG.Sporadic.Bridge.B.tcIndex,evalWord,map_mul,map_pow,mul_assoc,←he] using h

def reverseCoxeter :
    PresentedGroup (Sporadic.BabyMonster.coxeterMatrix.relationsSet ∪
      Relator.relatorSet Sporadic.BabyMonster.adjoinedRelators) →* B433 :=
  PresentedGroup.toGroup (f:=gen) (by
    intro r hr
    rcases hr with hc|he
    · obtain ⟨⟨i,j⟩,rfl⟩ := hc
      simpa only [Function.uncurry,CoxeterMatrix.relation,map_pow,map_mul,FreeGroup.lift_apply_of] using gen_coxeter i j
    · obtain ⟨t,ht,rfl⟩ := Relator.mem_relatorSet.mp he
      simp only [Sporadic.BabyMonster.adjoinedRelators_def,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact spider_eval
      · exact extra_one_eval
      · exact extra_two_eval)

def reverse : P.Group →* B433 :=
  reverseCoxeter.comp Sporadic.BabyMonster.mulEquivPresentedGroupCoxeterAppend.toMonoidHom

theorem reverse_presGen (i : ℕ) (hi : i<11) :
    reverse (CFSG.Sporadic.Bridge.presGen P i)=q (yGen 4 3 3 (idx i)) := by
  have hiP : i < P.generatorCount := by change i < 11; exact hi
  rw [CFSG.Sporadic.Bridge.presGen,dite_eq_left hiP]
  rw [reverse,MonoidHom.comp_apply]
  change reverseCoxeter (Sporadic.BabyMonster.mulEquivPresentedGroupCoxeterAppend
    (PresentedGroup.of ⟨i,hiP⟩)) = _
  refine (congrArg reverseCoxeter
    (Sporadic.BabyMonster.mulEquivPresentedGroupCoxeterAppend_apply_of ⟨i,hi⟩)).trans ?_
  change reverseCoxeter (PresentedGroup.of (⟨i,hi⟩ : Fin 11)) = _
  rw [reverseCoxeter,PresentedGroup.toGroup.of]
  rfl

private theorem b433Hom_q (x : U433) :
    CFSG.Sporadic.Bridge.B.b433Hom (q x) = CFSG.Sporadic.Bridge.B.u433Hom x := rfl

def equiv : B433 ≃* P.Group :=
  MonoidHom.toMulEquiv CFSG.Sporadic.Bridge.B.b433Hom reverse
    (by
      apply QuotientGroup.monoidHom_ext
      apply PresentedGroup.ext
      intro i
      change reverse (CFSG.Sporadic.Bridge.B.b433Hom (q (PresentedGroup.of i))) = q (PresentedGroup.of i)
      rw [←yGen_of_lt i.isLt,b433Hom_q,
        CFSG.Sporadic.Bridge.B.u433Hom_yGen i.isLt]
      change reverse (CFSG.Sporadic.Bridge.presGen P (idx i))=q (yGen 4 3 3 i)
      rw [reverse_presGen (idx i) (idx_spec ⟨i,by simpa only [ngen] using i.isLt⟩).1]
      rw [(idx_spec ⟨i,by simpa only [ngen] using i.isLt⟩).2])
    (by
      apply PresentedGroup.ext
      intro i
      have hi : i.val<11 := i.isLt
      change CFSG.Sporadic.Bridge.B.b433Hom (reverse (PresentedGroup.of i))=PresentedGroup.of i
      rw [←show CFSG.Sporadic.Bridge.presGen P i.val=PresentedGroup.of i from by
        simp only [CFSG.Sporadic.Bridge.presGen,dite_eq_left i.isLt]]
      rw [reverse_presGen i hi,b433Hom_q,
        CFSG.Sporadic.Bridge.B.u433Hom_yGen (by simpa only [ngen] using (idx_spec ⟨i,hi⟩).1)]
      change CFSG.Sporadic.Bridge.presGen P (idx (idx i))=CFSG.Sporadic.Bridge.presGen P i
      rw [(idx_spec ⟨i,hi⟩).2])
end BP
end SymmetricSubgroupAsymptotics.BabyMonsterPresentationReverse
