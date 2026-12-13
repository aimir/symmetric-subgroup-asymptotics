import CFSG.YGroups.Bound
import SymmetricSubgroupAsymptotics.External.CFSG.Models.YGroups
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
/- Literal carrier comparison only. OLD and upstream groups both have exactly
Coxeter+spider relations. No order, simplicity or recognition theorem is used. -/

section

noncomputable section
namespace SymmetricSubgroupAsymptotics.OldY332NumericRelabel
open CFSG.YGroups CFSG.Certificates.CosetEnumeration
local notation "A" => CFSG.Models.YGroups.arms332
local notation "N" => CFSG.Models.YGroups.Node A
local notation "Y" => YGroup 3 3 2
local notation "O" => CFSG.Models.YGroups.Group A

local instance : DecidableRel (CFSG.Models.YGroups.Adjacent A) := by
  rintro (_|⟨i,d⟩) (_|⟨j,e⟩) <;>
    dsimp only [CFSG.Models.YGroups.Adjacent] <;> infer_instance

def node : Fin 9 → N := ![none,
  some ⟨0,⟨0,by decide⟩⟩,some ⟨0,⟨1,by decide⟩⟩,
  some ⟨0,⟨2,by decide⟩⟩,
  some ⟨1,⟨0,by decide⟩⟩,some ⟨1,⟨1,by decide⟩⟩,some ⟨1,⟨2,by decide⟩⟩,
  some ⟨2,⟨0,by decide⟩⟩,some ⟨2,⟨1,by decide⟩⟩]

theorem node_bijective : Function.Bijective node := by decide +kernel

def nodeEquiv : Fin 9 ≃ N := Equiv.ofBijective node node_bijective

theorem num_node (i : Fin 9) : nodeEquiv.symm (node i)=i := nodeEquiv.symm_apply_apply i
theorem num_none : nodeEquiv.symm (none:N)=0 := num_node 0
theorem num_near (i:Fin 3) (d:Fin 2) :
    nodeEquiv.symm (CFSG.Models.YGroups.near A i d) =
      (![(![1,2] : Fin 2 → Fin 9),![4,5],![7,8]] : Fin 3 → Fin 2 → Fin 9) i d := by
  fin_cases i <;> fin_cases d
  · change nodeEquiv.symm (node (1 : Fin 9)) = 1
    exact num_node 1
  · change nodeEquiv.symm (node (2 : Fin 9)) = 2
    exact num_node 2
  · change nodeEquiv.symm (node (4 : Fin 9)) = 4
    exact num_node 4
  · change nodeEquiv.symm (node (5 : Fin 9)) = 5
    exact num_node 5
  · change nodeEquiv.symm (node (7 : Fin 9)) = 7
    exact num_node 7
  · change nodeEquiv.symm (node (8 : Fin 9)) = 8
    exact num_node 8

theorem adjacent_table : ∀ i j : Fin 9,
    CFSG.Models.YGroups.Adjacent A (node i) (node j) ↔
      (i.val,j.val) ∈ yEdges 3 3 2 ∨ (j.val,i.val) ∈ yEdges 3 3 2 := by decide +kernel

theorem edge_orientation : ∀ i j : Fin 9, i.val < j.val →
    ((j.val,i.val) ∉ yEdges 3 3 2) := by decide +kernel

private theorem eval_replicate {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']

private theorem pair_mem {s t : ℕ} (hst : s<t) (ht : t<9) :
    pairWord 3 3 2 s t ∈ yRels 3 3 2 := by
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter]
  have ht' : t < ngen 3 3 2 := by simpa only [ngen] using ht
  exact Or.inl (Or.inr ⟨s,hst.trans ht',t,⟨ht',by simpa using hst⟩,rfl⟩)

private theorem pair_pow {s t : ℕ} (hst : s<t) (ht : t<9) :
    (yGen 3 3 2 s*yGen 3 3 2 t)^pairExp 3 3 2 s t=1 := by
  have h := evalWord_yGen_of_mem (pair_mem hst ht)
  simpa only [pairWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one] using h

private theorem swap_pow {G : Type*} [Group G] {x y : G} (hx:x*x=1) (hy:y*y=1)
    {m : ℕ} (h:(y*x)^m=1) : (x*y)^m=1 := by
  have he : x*y=(y*x)⁻¹ := by rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]
  rw [he,inv_pow,h,inv_one]

private theorem ordered_pair (i j : Fin 9) (hne : i≠j) :
    (yGen 3 3 2 i*yGen 3 3 2 j)^
      (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2)=1 := by
  have hval : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h|h
  · have hp := pair_pow h j.isLt
    have he : pairExp 3 3 2 i.val j.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation i j h,or_false,pairExp]
    rwa [he] at hp
  · have hp := pair_pow h i.isLt
    have he : pairExp 3 3 2 j.val i.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation j i h,false_or,pairExp]
    rw [he] at hp
    exact swap_pow (yGen_mul_self 3 3 2 i) (yGen_mul_self 3 3 2 j) hp

private def oldGen (i : ℕ) : O := if h:i<9 then PresentedGroup.of (node ⟨i,h⟩) else 1

private theorem old_rels : ∀ w ∈ yRels 3 3 2, evalWord oldGen w=1 := by
  intro w hw
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter] at hw
  rcases hw with (⟨i,hi,rfl⟩|⟨i,hi,j,⟨hj,hij⟩,rfl⟩)|hsp
  · have hi10 : i < 9 := by simpa only [ngen] using hi
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (FreeGroup.of (node ⟨i,hi10⟩) ^ 2) = 1 :=
      PresentedGroup.one_of_mem (Or.inl ⟨_,rfl⟩)
    simpa only [map_pow,PresentedGroup.of,pow_two,map_mul] using hrel
  · have hi10 : i < 9 := by simpa only [ngen] using hi
    have hj10 : j < 9 := by simpa only [ngen] using hj
    let i' : Fin 9 := ⟨i, hi10⟩
    let j' : Fin 9 := ⟨j, hj10⟩
    rw [pairWord,eval_replicate]
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10,dif_pos hj10]
    have hlt : i < j := by simpa using hij
    have hn : node i' ≠ node j' := by
      intro he
      have hh := congrArg Fin.val (node_bijective.1 he)
      change i = j at hh
      omega
    by_cases he : (i,j)∈yEdges 3 3 2
    · rw [pairExp,if_pos he]
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 3) = 1 :=
        PresentedGroup.one_of_mem
          (Or.inr (Or.inl ⟨_,_,hn,(adjacent_table i' j').mpr (Or.inl he),rfl⟩))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
    · rw [pairExp,if_neg he]
      have ha : ¬CFSG.Models.YGroups.Adjacent A (node i') (node j') := by
        intro ha
        rcases (adjacent_table i' j').mp ha with h | h
        · exact he h
        · exact edge_orientation i' j' hlt h
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 2) = 1 :=
        PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨_,_,hn,ha,rfl⟩)))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
  · simp only [Nat.reduceLeDiff,and_self,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hsp
    subst w
    rw [eval_replicate]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A ^ 10) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr rfl)))
    rw [map_pow] at hrel
    have hword : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A) = evalWord oldGen (spiderWord 3 3) := by
      simp only [CFSG.Models.YGroups.spider,map_mul,mul_assoc]
      change _ = evalWord oldGen [0,1,2,0,4,5,0,7,8]
      simp only [evalWord_cons,evalWord_nil,mul_one]
      simp [oldGen,node,CFSG.Models.YGroups.near,CFSG.Models.YGroups.arms332,
        PresentedGroup.of,mul_assoc]
    rw [hword] at hrel
    exact hrel

def toOld : Y →* O := PresentedGroup.toGroup (f:=fun i : Fin (ngen 3 3 2) => oldGen i.val) (by
  rintro _ ⟨w,hw,rfl⟩
  rw [lift_wordFG,evalWord_congr (g':=oldGen)]
  · exact old_rels w hw
  · intro c hc
    simp [lt_ngen_of_mem_yRels hw c hc])

theorem toOld_y (i:Fin 9) : toOld (yGen 3 3 2 i)=PresentedGroup.of (node i) := by
  have hi : i.val < ngen 3 3 2 := by simpa only [ngen] using i.isLt
  rw [yGen_of_lt hi,toOld,PresentedGroup.toGroup.of]
  simp only [oldGen,dif_pos i.isLt]

def toNumeric : O →* Y := PresentedGroup.toGroup
    (f:=fun n => yGen 3 3 2 (nodeEquiv.symm n)) (by
  rintro _ (⟨n,rfl⟩|⟨n,m,hne,ha,rfl⟩|⟨n,m,hne,ha,rfl⟩|rfl)
  · simp only [map_pow,map_mul,FreeGroup.lift_apply_of,pow_two,yGen_mul_self]
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 3 3 2 i*yGen 3 3 2 j)^3=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 3 3 2 i*yGen 3 3 2 j)^2=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · simp only [CFSG.Models.YGroups.spider,map_pow,map_mul,FreeGroup.lift_apply_of,
      num_none,num_near,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    have h := evalWord_yGen_of_mem (p:=3) (q:=3) (r:=2)
      (w:=(List.replicate 10 (spiderWord 3 3)).flatten) (by decide +kernel)
    rw [eval_replicate] at h
    change (yGen 3 3 2 0*yGen 3 3 2 1*yGen 3 3 2 2*
      yGen 3 3 2 0*yGen 3 3 2 4*yGen 3 3 2 5*
      yGen 3 3 2 0*yGen 3 3 2 7*yGen 3 3 2 8)^10=1
    simpa only [spiderWord,evalWord_cons,evalWord_nil,mul_one,mul_assoc] using h)

theorem toNumeric_of (i:Fin 9) :
    toNumeric (PresentedGroup.of (node i))=yGen 3 3 2 i := by
  rw [toNumeric,PresentedGroup.toGroup.of]
  change yGen 3 3 2 (nodeEquiv.symm (nodeEquiv i))=yGen 3 3 2 i
  rw [nodeEquiv.symm_apply_apply]

def equiv : Y ≃* O := MonoidHom.toMulEquiv toOld toNumeric
  (by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    let j : Fin 9 := ⟨i.val, by simpa only [ngen] using i.isLt⟩
    calc
      toNumeric (toOld (PresentedGroup.of i)) =
          toNumeric (toOld (yGen 3 3 2 i.val)) :=
        congrArg (fun x => toNumeric (toOld x)) (yGen_of_lt i.isLt).symm
      _ = toNumeric (PresentedGroup.of (node j)) := congrArg toNumeric (toOld_y j)
      _ = yGen 3 3 2 j.val := toNumeric_of j
      _ = yGen 3 3 2 i.val := rfl
      _ = PresentedGroup.of i := yGen_of_lt i.isLt)
  (by
    apply PresentedGroup.ext
    intro n
    obtain ⟨i,rfl⟩ := node_bijective.2 n
    rw [MonoidHom.comp_apply,MonoidHom.id_apply,toNumeric_of,toOld_y])
end SymmetricSubgroupAsymptotics.OldY332NumericRelabel

end

end

/- Literal carrier comparison only. OLD and upstream groups both have exactly
Coxeter+spider relations. No order, simplicity or recognition theorem is used. -/

section

noncomputable section
namespace SymmetricSubgroupAsymptotics.OldY432NumericRelabel
open CFSG.YGroups CFSG.Certificates.CosetEnumeration
local notation "A" => CFSG.Models.YGroups.arms432
local notation "N" => CFSG.Models.YGroups.Node A
local notation "Y" => YGroup 4 3 2
local notation "O" => CFSG.Models.YGroups.Group A

local instance : DecidableRel (CFSG.Models.YGroups.Adjacent A) := by
  rintro (_|⟨i,d⟩) (_|⟨j,e⟩) <;>
    dsimp only [CFSG.Models.YGroups.Adjacent] <;> infer_instance

def node : Fin 10 → N := ![none,
  some ⟨0,⟨0,by decide⟩⟩,some ⟨0,⟨1,by decide⟩⟩,
  some ⟨0,⟨2,by decide⟩⟩,some ⟨0,⟨3,by decide⟩⟩,
  some ⟨1,⟨0,by decide⟩⟩,some ⟨1,⟨1,by decide⟩⟩,some ⟨1,⟨2,by decide⟩⟩,
  some ⟨2,⟨0,by decide⟩⟩,some ⟨2,⟨1,by decide⟩⟩]

theorem node_bijective : Function.Bijective node := by decide +kernel

def nodeEquiv : Fin 10 ≃ N := Equiv.ofBijective node node_bijective

theorem num_node (i : Fin 10) : nodeEquiv.symm (node i)=i := nodeEquiv.symm_apply_apply i
theorem num_none : nodeEquiv.symm (none:N)=0 := num_node 0
theorem num_near (i:Fin 3) (d:Fin 2) :
    nodeEquiv.symm (CFSG.Models.YGroups.near A i d) =
      (![(![1,2] : Fin 2 → Fin 10),![5,6],![8,9]] : Fin 3 → Fin 2 → Fin 10) i d := by
  fin_cases i <;> fin_cases d
  · change nodeEquiv.symm (node (1 : Fin 10)) = 1
    exact num_node 1
  · change nodeEquiv.symm (node (2 : Fin 10)) = 2
    exact num_node 2
  · change nodeEquiv.symm (node (5 : Fin 10)) = 5
    exact num_node 5
  · change nodeEquiv.symm (node (6 : Fin 10)) = 6
    exact num_node 6
  · change nodeEquiv.symm (node (8 : Fin 10)) = 8
    exact num_node 8
  · change nodeEquiv.symm (node (9 : Fin 10)) = 9
    exact num_node 9

theorem adjacent_table : ∀ i j : Fin 10,
    CFSG.Models.YGroups.Adjacent A (node i) (node j) ↔
      (i.val,j.val) ∈ yEdges 4 3 2 ∨ (j.val,i.val) ∈ yEdges 4 3 2 := by decide +kernel

theorem edge_orientation : ∀ i j : Fin 10, i.val < j.val →
    ((j.val,i.val) ∉ yEdges 4 3 2) := by decide +kernel

private theorem eval_replicate {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']

private theorem pair_mem {s t : ℕ} (hst : s<t) (ht : t<10) :
    pairWord 4 3 2 s t ∈ yRels 4 3 2 := by
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter]
  have ht' : t < ngen 4 3 2 := by simpa only [ngen] using ht
  exact Or.inl (Or.inr ⟨s,hst.trans ht',t,⟨ht',by simpa using hst⟩,rfl⟩)

private theorem pair_pow {s t : ℕ} (hst : s<t) (ht : t<10) :
    (yGen 4 3 2 s*yGen 4 3 2 t)^pairExp 4 3 2 s t=1 := by
  have h := evalWord_yGen_of_mem (pair_mem hst ht)
  simpa only [pairWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one] using h

private theorem swap_pow {G : Type*} [Group G] {x y : G} (hx:x*x=1) (hy:y*y=1)
    {m : ℕ} (h:(y*x)^m=1) : (x*y)^m=1 := by
  have he : x*y=(y*x)⁻¹ := by rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]
  rw [he,inv_pow,h,inv_one]

private theorem ordered_pair (i j : Fin 10) (hne : i≠j) :
    (yGen 4 3 2 i*yGen 4 3 2 j)^
      (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2)=1 := by
  have hval : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h|h
  · have hp := pair_pow h j.isLt
    have he : pairExp 4 3 2 i.val j.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation i j h,or_false,pairExp]
    rwa [he] at hp
  · have hp := pair_pow h i.isLt
    have he : pairExp 4 3 2 j.val i.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation j i h,false_or,pairExp]
    rw [he] at hp
    exact swap_pow (yGen_mul_self 4 3 2 i) (yGen_mul_self 4 3 2 j) hp

private def oldGen (i : ℕ) : O := if h:i<10 then PresentedGroup.of (node ⟨i,h⟩) else 1

private theorem old_rels : ∀ w ∈ yRels 4 3 2, evalWord oldGen w=1 := by
  intro w hw
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter] at hw
  rcases hw with (⟨i,hi,rfl⟩|⟨i,hi,j,⟨hj,hij⟩,rfl⟩)|hsp
  · have hi10 : i < 10 := by simpa only [ngen] using hi
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (FreeGroup.of (node ⟨i,hi10⟩) ^ 2) = 1 :=
      PresentedGroup.one_of_mem (Or.inl ⟨_,rfl⟩)
    simpa only [map_pow,PresentedGroup.of,pow_two,map_mul] using hrel
  · have hi10 : i < 10 := by simpa only [ngen] using hi
    have hj10 : j < 10 := by simpa only [ngen] using hj
    let i' : Fin 10 := ⟨i, hi10⟩
    let j' : Fin 10 := ⟨j, hj10⟩
    rw [pairWord,eval_replicate]
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10,dif_pos hj10]
    have hlt : i < j := by simpa using hij
    have hn : node i' ≠ node j' := by
      intro he
      have hh := congrArg Fin.val (node_bijective.1 he)
      change i = j at hh
      omega
    by_cases he : (i,j)∈yEdges 4 3 2
    · rw [pairExp,if_pos he]
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 3) = 1 :=
        PresentedGroup.one_of_mem
          (Or.inr (Or.inl ⟨_,_,hn,(adjacent_table i' j').mpr (Or.inl he),rfl⟩))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
    · rw [pairExp,if_neg he]
      have ha : ¬CFSG.Models.YGroups.Adjacent A (node i') (node j') := by
        intro ha
        rcases (adjacent_table i' j').mp ha with h | h
        · exact he h
        · exact edge_orientation i' j' hlt h
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 2) = 1 :=
        PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨_,_,hn,ha,rfl⟩)))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
  · simp only [Nat.reduceLeDiff,and_self,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hsp
    subst w
    rw [eval_replicate]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A ^ 10) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr rfl)))
    rw [map_pow] at hrel
    have hword : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A) = evalWord oldGen (spiderWord 4 3) := by
      simp only [CFSG.Models.YGroups.spider,map_mul,mul_assoc]
      change _ = evalWord oldGen [0,1,2,0,5,6,0,8,9]
      simp only [evalWord_cons,evalWord_nil,mul_one]
      simp [oldGen,node,CFSG.Models.YGroups.near,CFSG.Models.YGroups.arms432,
        PresentedGroup.of,mul_assoc]
    rw [hword] at hrel
    exact hrel

def toOld : Y →* O := PresentedGroup.toGroup (f:=fun i : Fin (ngen 4 3 2) => oldGen i.val) (by
  rintro _ ⟨w,hw,rfl⟩
  rw [lift_wordFG,evalWord_congr (g':=oldGen)]
  · exact old_rels w hw
  · intro c hc
    simp [lt_ngen_of_mem_yRels hw c hc])

theorem toOld_y (i:Fin 10) : toOld (yGen 4 3 2 i)=PresentedGroup.of (node i) := by
  have hi : i.val < ngen 4 3 2 := by simpa only [ngen] using i.isLt
  rw [yGen_of_lt hi,toOld,PresentedGroup.toGroup.of]
  simp only [oldGen,dif_pos i.isLt]

def toNumeric : O →* Y := PresentedGroup.toGroup
    (f:=fun n => yGen 4 3 2 (nodeEquiv.symm n)) (by
  rintro _ (⟨n,rfl⟩|⟨n,m,hne,ha,rfl⟩|⟨n,m,hne,ha,rfl⟩|rfl)
  · simp only [map_pow,map_mul,FreeGroup.lift_apply_of,pow_two,yGen_mul_self]
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 3 2 i*yGen 4 3 2 j)^3=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 3 2 i*yGen 4 3 2 j)^2=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · simp only [CFSG.Models.YGroups.spider,map_pow,map_mul,FreeGroup.lift_apply_of,
      num_none,num_near,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    have h := evalWord_yGen_of_mem (p:=4) (q:=3) (r:=2)
      (w:=(List.replicate 10 (spiderWord 4 3)).flatten) (by decide +kernel)
    rw [eval_replicate] at h
    change (yGen 4 3 2 0*yGen 4 3 2 1*yGen 4 3 2 2*
      yGen 4 3 2 0*yGen 4 3 2 5*yGen 4 3 2 6*
      yGen 4 3 2 0*yGen 4 3 2 8*yGen 4 3 2 9)^10=1
    simpa only [spiderWord,evalWord_cons,evalWord_nil,mul_one,mul_assoc] using h)

theorem toNumeric_of (i:Fin 10) :
    toNumeric (PresentedGroup.of (node i))=yGen 4 3 2 i := by
  rw [toNumeric,PresentedGroup.toGroup.of]
  change yGen 4 3 2 (nodeEquiv.symm (nodeEquiv i))=yGen 4 3 2 i
  rw [nodeEquiv.symm_apply_apply]

def equiv : Y ≃* O := MonoidHom.toMulEquiv toOld toNumeric
  (by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    let j : Fin 10 := ⟨i.val, by simpa only [ngen] using i.isLt⟩
    calc
      toNumeric (toOld (PresentedGroup.of i)) =
          toNumeric (toOld (yGen 4 3 2 i.val)) :=
        congrArg (fun x => toNumeric (toOld x)) (yGen_of_lt i.isLt).symm
      _ = toNumeric (PresentedGroup.of (node j)) := congrArg toNumeric (toOld_y j)
      _ = yGen 4 3 2 j.val := toNumeric_of j
      _ = yGen 4 3 2 i.val := rfl
      _ = PresentedGroup.of i := yGen_of_lt i.isLt)
  (by
    apply PresentedGroup.ext
    intro n
    obtain ⟨i,rfl⟩ := node_bijective.2 n
    rw [MonoidHom.comp_apply,MonoidHom.id_apply,toNumeric_of,toOld_y])
end SymmetricSubgroupAsymptotics.OldY432NumericRelabel

end

end

/- Literal carrier comparison only. OLD and upstream groups both have exactly
Coxeter+spider relations. No order, simplicity or recognition theorem is used. -/

section

noncomputable section
namespace SymmetricSubgroupAsymptotics.OldY433NumericRelabel
open CFSG.YGroups CFSG.Certificates.CosetEnumeration
local notation "A" => CFSG.Models.YGroups.arms433
local notation "N" => CFSG.Models.YGroups.Node A
local notation "Y" => YGroup 4 3 3
local notation "O" => CFSG.Models.YGroups.Group A

local instance : DecidableRel (CFSG.Models.YGroups.Adjacent A) := by
  rintro (_|⟨i,d⟩) (_|⟨j,e⟩) <;>
    dsimp only [CFSG.Models.YGroups.Adjacent] <;> infer_instance

def node : Fin 11 → N := ![none,
  some ⟨0,⟨0,by decide⟩⟩,some ⟨0,⟨1,by decide⟩⟩,
  some ⟨0,⟨2,by decide⟩⟩,some ⟨0,⟨3,by decide⟩⟩,
  some ⟨1,⟨0,by decide⟩⟩,some ⟨1,⟨1,by decide⟩⟩,some ⟨1,⟨2,by decide⟩⟩,
  some ⟨2,⟨0,by decide⟩⟩,some ⟨2,⟨1,by decide⟩⟩,some ⟨2,⟨2,by decide⟩⟩]

theorem node_bijective : Function.Bijective node := by decide +kernel

def nodeEquiv : Fin 11 ≃ N := Equiv.ofBijective node node_bijective

theorem num_node (i : Fin 11) : nodeEquiv.symm (node i)=i := nodeEquiv.symm_apply_apply i
theorem num_none : nodeEquiv.symm (none:N)=0 := num_node 0
theorem num_near (i:Fin 3) (d:Fin 2) :
    nodeEquiv.symm (CFSG.Models.YGroups.near A i d) =
      (![(![1,2] : Fin 2 → Fin 11),![5,6],![8,9]] : Fin 3 → Fin 2 → Fin 11) i d := by
  fin_cases i <;> fin_cases d
  · change nodeEquiv.symm (node (1 : Fin 11)) = 1
    exact num_node 1
  · change nodeEquiv.symm (node (2 : Fin 11)) = 2
    exact num_node 2
  · change nodeEquiv.symm (node (5 : Fin 11)) = 5
    exact num_node 5
  · change nodeEquiv.symm (node (6 : Fin 11)) = 6
    exact num_node 6
  · change nodeEquiv.symm (node (8 : Fin 11)) = 8
    exact num_node 8
  · change nodeEquiv.symm (node (9 : Fin 11)) = 9
    exact num_node 9

theorem adjacent_table : ∀ i j : Fin 11,
    CFSG.Models.YGroups.Adjacent A (node i) (node j) ↔
      (i.val,j.val) ∈ yEdges 4 3 3 ∨ (j.val,i.val) ∈ yEdges 4 3 3 := by decide +kernel

theorem edge_orientation : ∀ i j : Fin 11, i.val < j.val →
    ((j.val,i.val) ∉ yEdges 4 3 3) := by decide +kernel

private theorem eval_replicate {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']

private theorem pair_mem {s t : ℕ} (hst : s<t) (ht : t<11) :
    pairWord 4 3 3 s t ∈ yRels 4 3 3 := by
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter]
  have ht' : t < ngen 4 3 3 := by simpa only [ngen] using ht
  exact Or.inl (Or.inr ⟨s,hst.trans ht',t,⟨ht',by simpa using hst⟩,rfl⟩)

private theorem pair_pow {s t : ℕ} (hst : s<t) (ht : t<11) :
    (yGen 4 3 3 s*yGen 4 3 3 t)^pairExp 4 3 3 s t=1 := by
  have h := evalWord_yGen_of_mem (pair_mem hst ht)
  simpa only [pairWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one] using h

private theorem swap_pow {G : Type*} [Group G] {x y : G} (hx:x*x=1) (hy:y*y=1)
    {m : ℕ} (h:(y*x)^m=1) : (x*y)^m=1 := by
  have he : x*y=(y*x)⁻¹ := by rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]
  rw [he,inv_pow,h,inv_one]

private theorem ordered_pair (i j : Fin 11) (hne : i≠j) :
    (yGen 4 3 3 i*yGen 4 3 3 j)^
      (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2)=1 := by
  have hval : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h|h
  · have hp := pair_pow h j.isLt
    have he : pairExp 4 3 3 i.val j.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation i j h,or_false,pairExp]
    rwa [he] at hp
  · have hp := pair_pow h i.isLt
    have he : pairExp 4 3 3 j.val i.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation j i h,false_or,pairExp]
    rw [he] at hp
    exact swap_pow (yGen_mul_self 4 3 3 i) (yGen_mul_self 4 3 3 j) hp

private def oldGen (i : ℕ) : O := if h:i<11 then PresentedGroup.of (node ⟨i,h⟩) else 1

private theorem old_rels : ∀ w ∈ yRels 4 3 3, evalWord oldGen w=1 := by
  intro w hw
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter] at hw
  rcases hw with (⟨i,hi,rfl⟩|⟨i,hi,j,⟨hj,hij⟩,rfl⟩)|hsp
  · have hi10 : i < 11 := by simpa only [ngen] using hi
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (FreeGroup.of (node ⟨i,hi10⟩) ^ 2) = 1 :=
      PresentedGroup.one_of_mem (Or.inl ⟨_,rfl⟩)
    simpa only [map_pow,PresentedGroup.of,pow_two,map_mul] using hrel
  · have hi10 : i < 11 := by simpa only [ngen] using hi
    have hj10 : j < 11 := by simpa only [ngen] using hj
    let i' : Fin 11 := ⟨i, hi10⟩
    let j' : Fin 11 := ⟨j, hj10⟩
    rw [pairWord,eval_replicate]
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10,dif_pos hj10]
    have hlt : i < j := by simpa using hij
    have hn : node i' ≠ node j' := by
      intro he
      have hh := congrArg Fin.val (node_bijective.1 he)
      change i = j at hh
      omega
    by_cases he : (i,j)∈yEdges 4 3 3
    · rw [pairExp,if_pos he]
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 3) = 1 :=
        PresentedGroup.one_of_mem
          (Or.inr (Or.inl ⟨_,_,hn,(adjacent_table i' j').mpr (Or.inl he),rfl⟩))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
    · rw [pairExp,if_neg he]
      have ha : ¬CFSG.Models.YGroups.Adjacent A (node i') (node j') := by
        intro ha
        rcases (adjacent_table i' j').mp ha with h | h
        · exact he h
        · exact edge_orientation i' j' hlt h
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 2) = 1 :=
        PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨_,_,hn,ha,rfl⟩)))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
  · simp only [Nat.reduceLeDiff,and_self,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hsp
    subst w
    rw [eval_replicate]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A ^ 10) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr rfl)))
    rw [map_pow] at hrel
    have hword : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A) = evalWord oldGen (spiderWord 4 3) := by
      simp only [CFSG.Models.YGroups.spider,map_mul,mul_assoc]
      change _ = evalWord oldGen [0,1,2,0,5,6,0,8,9]
      simp only [evalWord_cons,evalWord_nil,mul_one]
      simp [oldGen,node,CFSG.Models.YGroups.near,CFSG.Models.YGroups.arms433,
        PresentedGroup.of,mul_assoc]
    rw [hword] at hrel
    exact hrel

def toOld : Y →* O := PresentedGroup.toGroup (f:=fun i : Fin (ngen 4 3 3) => oldGen i.val) (by
  rintro _ ⟨w,hw,rfl⟩
  rw [lift_wordFG,evalWord_congr (g':=oldGen)]
  · exact old_rels w hw
  · intro c hc
    simp [lt_ngen_of_mem_yRels hw c hc])

theorem toOld_y (i:Fin 11) : toOld (yGen 4 3 3 i)=PresentedGroup.of (node i) := by
  have hi : i.val < ngen 4 3 3 := by simpa only [ngen] using i.isLt
  rw [yGen_of_lt hi,toOld,PresentedGroup.toGroup.of]
  simp only [oldGen,dif_pos i.isLt]

def toNumeric : O →* Y := PresentedGroup.toGroup
    (f:=fun n => yGen 4 3 3 (nodeEquiv.symm n)) (by
  rintro _ (⟨n,rfl⟩|⟨n,m,hne,ha,rfl⟩|⟨n,m,hne,ha,rfl⟩|rfl)
  · simp only [map_pow,map_mul,FreeGroup.lift_apply_of,pow_two,yGen_mul_self]
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 3 3 i*yGen 4 3 3 j)^3=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 3 3 i*yGen 4 3 3 j)^2=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · simp only [CFSG.Models.YGroups.spider,map_pow,map_mul,FreeGroup.lift_apply_of,
      num_none,num_near,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    have h := evalWord_yGen_of_mem (p:=4) (q:=3) (r:=3)
      (w:=(List.replicate 10 (spiderWord 4 3)).flatten) (by decide +kernel)
    rw [eval_replicate] at h
    change (yGen 4 3 3 0*yGen 4 3 3 1*yGen 4 3 3 2*
      yGen 4 3 3 0*yGen 4 3 3 5*yGen 4 3 3 6*
      yGen 4 3 3 0*yGen 4 3 3 8*yGen 4 3 3 9)^10=1
    simpa only [spiderWord,evalWord_cons,evalWord_nil,mul_one,mul_assoc] using h)

theorem toNumeric_of (i:Fin 11) :
    toNumeric (PresentedGroup.of (node i))=yGen 4 3 3 i := by
  rw [toNumeric,PresentedGroup.toGroup.of]
  change yGen 4 3 3 (nodeEquiv.symm (nodeEquiv i))=yGen 4 3 3 i
  rw [nodeEquiv.symm_apply_apply]

def equiv : Y ≃* O := MonoidHom.toMulEquiv toOld toNumeric
  (by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    let j : Fin 11 := ⟨i.val, by simpa only [ngen] using i.isLt⟩
    calc
      toNumeric (toOld (PresentedGroup.of i)) =
          toNumeric (toOld (yGen 4 3 3 i.val)) :=
        congrArg (fun x => toNumeric (toOld x)) (yGen_of_lt i.isLt).symm
      _ = toNumeric (PresentedGroup.of (node j)) := congrArg toNumeric (toOld_y j)
      _ = yGen 4 3 3 j.val := toNumeric_of j
      _ = yGen 4 3 3 i.val := rfl
      _ = PresentedGroup.of i := yGen_of_lt i.isLt)
  (by
    apply PresentedGroup.ext
    intro n
    obtain ⟨i,rfl⟩ := node_bijective.2 n
    rw [MonoidHom.comp_apply,MonoidHom.id_apply,toNumeric_of,toOld_y])
end SymmetricSubgroupAsymptotics.OldY433NumericRelabel

end

end

/- Literal carrier comparison only. OLD and upstream groups both have exactly
Coxeter+spider relations. No order, simplicity or recognition theorem is used. -/

section

noncomputable section
namespace SymmetricSubgroupAsymptotics.OldY442NumericRelabel
open CFSG.YGroups CFSG.Certificates.CosetEnumeration
local notation "A" => CFSG.Models.YGroups.arms442
local notation "N" => CFSG.Models.YGroups.Node A
local notation "Y" => YGroup 4 4 2
local notation "O" => CFSG.Models.YGroups.Group A

local instance : DecidableRel (CFSG.Models.YGroups.Adjacent A) := by
  rintro (_|⟨i,d⟩) (_|⟨j,e⟩) <;>
    dsimp only [CFSG.Models.YGroups.Adjacent] <;> infer_instance

def node : Fin 11 → N := ![none,
  some ⟨0,⟨0,by decide⟩⟩,some ⟨0,⟨1,by decide⟩⟩,
  some ⟨0,⟨2,by decide⟩⟩,some ⟨0,⟨3,by decide⟩⟩,
  some ⟨1,⟨0,by decide⟩⟩,some ⟨1,⟨1,by decide⟩⟩,some ⟨1,⟨2,by decide⟩⟩,some ⟨1,⟨3,by decide⟩⟩,
  some ⟨2,⟨0,by decide⟩⟩,some ⟨2,⟨1,by decide⟩⟩]

theorem node_bijective : Function.Bijective node := by decide +kernel

def nodeEquiv : Fin 11 ≃ N := Equiv.ofBijective node node_bijective

theorem num_node (i : Fin 11) : nodeEquiv.symm (node i)=i := nodeEquiv.symm_apply_apply i
theorem num_none : nodeEquiv.symm (none:N)=0 := num_node 0
theorem num_near (i:Fin 3) (d:Fin 2) :
    nodeEquiv.symm (CFSG.Models.YGroups.near A i d) =
      (![(![1,2] : Fin 2 → Fin 11),![5,6],![9,10]] : Fin 3 → Fin 2 → Fin 11) i d := by
  fin_cases i <;> fin_cases d
  · change nodeEquiv.symm (node (1 : Fin 11)) = 1
    exact num_node 1
  · change nodeEquiv.symm (node (2 : Fin 11)) = 2
    exact num_node 2
  · change nodeEquiv.symm (node (5 : Fin 11)) = 5
    exact num_node 5
  · change nodeEquiv.symm (node (6 : Fin 11)) = 6
    exact num_node 6
  · change nodeEquiv.symm (node (9 : Fin 11)) = 9
    exact num_node 9
  · change nodeEquiv.symm (node (10 : Fin 11)) = 10
    exact num_node 10

theorem adjacent_table : ∀ i j : Fin 11,
    CFSG.Models.YGroups.Adjacent A (node i) (node j) ↔
      (i.val,j.val) ∈ yEdges 4 4 2 ∨ (j.val,i.val) ∈ yEdges 4 4 2 := by decide +kernel

theorem edge_orientation : ∀ i j : Fin 11, i.val < j.val →
    ((j.val,i.val) ∉ yEdges 4 4 2) := by decide +kernel

private theorem eval_replicate {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']

private theorem pair_mem {s t : ℕ} (hst : s<t) (ht : t<11) :
    pairWord 4 4 2 s t ∈ yRels 4 4 2 := by
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter]
  have ht' : t < ngen 4 4 2 := by simpa only [ngen] using ht
  exact Or.inl (Or.inr ⟨s,hst.trans ht',t,⟨ht',by simpa using hst⟩,rfl⟩)

private theorem pair_pow {s t : ℕ} (hst : s<t) (ht : t<11) :
    (yGen 4 4 2 s*yGen 4 4 2 t)^pairExp 4 4 2 s t=1 := by
  have h := evalWord_yGen_of_mem (pair_mem hst ht)
  simpa only [pairWord,eval_replicate,evalWord_cons,evalWord_nil,mul_one] using h

private theorem swap_pow {G : Type*} [Group G] {x y : G} (hx:x*x=1) (hy:y*y=1)
    {m : ℕ} (h:(y*x)^m=1) : (x*y)^m=1 := by
  have he : x*y=(y*x)⁻¹ := by rw [mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy]
  rw [he,inv_pow,h,inv_one]

private theorem ordered_pair (i j : Fin 11) (hne : i≠j) :
    (yGen 4 4 2 i*yGen 4 4 2 j)^
      (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2)=1 := by
  have hval : i.val≠j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h|h
  · have hp := pair_pow h j.isLt
    have he : pairExp 4 4 2 i.val j.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation i j h,or_false,pairExp]
    rwa [he] at hp
  · have hp := pair_pow h i.isLt
    have he : pairExp 4 4 2 j.val i.val=
        (if CFSG.Models.YGroups.Adjacent A (node i) (node j) then 3 else 2) := by
      simp only [adjacent_table,edge_orientation j i h,false_or,pairExp]
    rw [he] at hp
    exact swap_pow (yGen_mul_self 4 4 2 i) (yGen_mul_self 4 4 2 j) hp

private def oldGen (i : ℕ) : O := if h:i<11 then PresentedGroup.of (node ⟨i,h⟩) else 1

private theorem old_rels : ∀ w ∈ yRels 4 4 2, evalWord oldGen w=1 := by
  intro w hw
  simp only [yRels,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,List.mem_filter] at hw
  rcases hw with (⟨i,hi,rfl⟩|⟨i,hi,j,⟨hj,hij⟩,rfl⟩)|hsp
  · have hi10 : i < 11 := by simpa only [ngen] using hi
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (FreeGroup.of (node ⟨i,hi10⟩) ^ 2) = 1 :=
      PresentedGroup.one_of_mem (Or.inl ⟨_,rfl⟩)
    simpa only [map_pow,PresentedGroup.of,pow_two,map_mul] using hrel
  · have hi10 : i < 11 := by simpa only [ngen] using hi
    have hj10 : j < 11 := by simpa only [ngen] using hj
    let i' : Fin 11 := ⟨i, hi10⟩
    let j' : Fin 11 := ⟨j, hj10⟩
    rw [pairWord,eval_replicate]
    simp only [evalWord_cons,evalWord_nil,mul_one,oldGen,dif_pos hi10,dif_pos hj10]
    have hlt : i < j := by simpa using hij
    have hn : node i' ≠ node j' := by
      intro he
      have hh := congrArg Fin.val (node_bijective.1 he)
      change i = j at hh
      omega
    by_cases he : (i,j)∈yEdges 4 4 2
    · rw [pairExp,if_pos he]
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 3) = 1 :=
        PresentedGroup.one_of_mem
          (Or.inr (Or.inl ⟨_,_,hn,(adjacent_table i' j').mpr (Or.inl he),rfl⟩))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
    · rw [pairExp,if_neg he]
      have ha : ¬CFSG.Models.YGroups.Adjacent A (node i') (node j') := by
        intro ha
        rcases (adjacent_table i' j').mp ha with h | h
        · exact he h
        · exact edge_orientation i' j' hlt h
      have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
          ((FreeGroup.of (node i') * FreeGroup.of (node j')) ^ 2) = 1 :=
        PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨_,_,hn,ha,rfl⟩)))
      simpa only [map_pow,map_mul,PresentedGroup.of] using hrel
  · simp only [Nat.reduceLeDiff,and_self,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hsp
    subst w
    rw [eval_replicate]
    have hrel : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A ^ 10) = 1 :=
      PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr rfl)))
    rw [map_pow] at hrel
    have hword : PresentedGroup.mk (CFSG.Models.YGroups.relations A)
        (CFSG.Models.YGroups.spider A) = evalWord oldGen (spiderWord 4 4) := by
      simp only [CFSG.Models.YGroups.spider,map_mul,mul_assoc]
      change _ = evalWord oldGen [0,1,2,0,5,6,0,9,10]
      simp only [evalWord_cons,evalWord_nil,mul_one]
      simp [oldGen,node,CFSG.Models.YGroups.near,CFSG.Models.YGroups.arms442,
        PresentedGroup.of,mul_assoc]
    rw [hword] at hrel
    exact hrel

def toOld : Y →* O := PresentedGroup.toGroup (f:=fun i : Fin (ngen 4 4 2) => oldGen i.val) (by
  rintro _ ⟨w,hw,rfl⟩
  rw [lift_wordFG,evalWord_congr (g':=oldGen)]
  · exact old_rels w hw
  · intro c hc
    simp [lt_ngen_of_mem_yRels hw c hc])

theorem toOld_y (i:Fin 11) : toOld (yGen 4 4 2 i)=PresentedGroup.of (node i) := by
  have hi : i.val < ngen 4 4 2 := by simpa only [ngen] using i.isLt
  rw [yGen_of_lt hi,toOld,PresentedGroup.toGroup.of]
  simp only [oldGen,dif_pos i.isLt]

def toNumeric : O →* Y := PresentedGroup.toGroup
    (f:=fun n => yGen 4 4 2 (nodeEquiv.symm n)) (by
  rintro _ (⟨n,rfl⟩|⟨n,m,hne,ha,rfl⟩|⟨n,m,hne,ha,rfl⟩|rfl)
  · simp only [map_pow,map_mul,FreeGroup.lift_apply_of,pow_two,yGen_mul_self]
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 4 2 i*yGen 4 4 2 j)^3=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · obtain ⟨i,rfl⟩ := node_bijective.2 n
    obtain ⟨j,rfl⟩ := node_bijective.2 m
    have hn : i≠j := fun h => hne (congrArg node h)
    simp only [map_pow,map_mul,FreeGroup.lift_apply_of]
    simp only [num_node]
    change (yGen 4 4 2 i*yGen 4 4 2 j)^2=1
    simpa only [ha,↓reduceIte] using ordered_pair i j hn
  · simp only [CFSG.Models.YGroups.spider,map_pow,map_mul,FreeGroup.lift_apply_of,
      num_none,num_near,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    have h := evalWord_yGen_of_mem (p:=4) (q:=4) (r:=2)
      (w:=(List.replicate 10 (spiderWord 4 4)).flatten) (by decide +kernel)
    rw [eval_replicate] at h
    change (yGen 4 4 2 0*yGen 4 4 2 1*yGen 4 4 2 2*
      yGen 4 4 2 0*yGen 4 4 2 5*yGen 4 4 2 6*
      yGen 4 4 2 0*yGen 4 4 2 9*yGen 4 4 2 10)^10=1
    simpa only [spiderWord,evalWord_cons,evalWord_nil,mul_one,mul_assoc] using h)

theorem toNumeric_of (i:Fin 11) :
    toNumeric (PresentedGroup.of (node i))=yGen 4 4 2 i := by
  rw [toNumeric,PresentedGroup.toGroup.of]
  change yGen 4 4 2 (nodeEquiv.symm (nodeEquiv i))=yGen 4 4 2 i
  rw [nodeEquiv.symm_apply_apply]

def equiv : Y ≃* O := MonoidHom.toMulEquiv toOld toNumeric
  (by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    let j : Fin 11 := ⟨i.val, by simpa only [ngen] using i.isLt⟩
    calc
      toNumeric (toOld (PresentedGroup.of i)) =
          toNumeric (toOld (yGen 4 4 2 i.val)) :=
        congrArg (fun x => toNumeric (toOld x)) (yGen_of_lt i.isLt).symm
      _ = toNumeric (PresentedGroup.of (node j)) := congrArg toNumeric (toOld_y j)
      _ = yGen 4 4 2 j.val := toNumeric_of j
      _ = yGen 4 4 2 i.val := rfl
      _ = PresentedGroup.of i := yGen_of_lt i.isLt)
  (by
    apply PresentedGroup.ext
    intro n
    obtain ⟨i,rfl⟩ := node_bijective.2 n
    rw [MonoidHom.comp_apply,MonoidHom.id_apply,toNumeric_of,toOld_y])
end SymmetricSubgroupAsymptotics.OldY442NumericRelabel

end

end
