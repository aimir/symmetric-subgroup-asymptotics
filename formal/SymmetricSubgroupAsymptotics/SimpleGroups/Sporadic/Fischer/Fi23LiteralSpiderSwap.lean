/- Apache-2.0. Adapted literal proof from AxiomMath/CFSG69cb972,
CFSG/YGroups/Y443/Tri/Parabolic2.lean, SpiderSwap section.
Only the seven-node Y222 support is used; indices9,10 are renamed8,9
for the actual Y432 diagram. No Monster theorem or classification imported. -/
import CFSG.YGroups.Defs
import CFSG.Certificates.CosetFacts
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.NormNum
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23LiteralSpiderSwap
open CFSG.YGroups
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons evalWord_append)
local notation "yg" => yGen 4 3 2
private def Comm4 (s t : ℕ) : Prop :=
  [s,t,s,t] ∈ yRels 4 3 2 ∨ [t,s,t,s] ∈ yRels 4 3 2
private instance (s t : ℕ) : Decidable (Comm4 s t) := by unfold Comm4; infer_instance
private theorem pair_commute (s t : ℕ) (h : [s,t,s,t] ∈ yRels 4 3 2) :
    yg s * yg t = yg t * yg s := by
  have hh := evalWord_yGen_of_mem h
  have hp : (yg s*yg t)*(yg s*yg t)=1 := by
    simpa only [evalWord_cons,evalWord_nil,mul_one,mul_assoc] using hh
  have hi := inv_eq_of_mul_eq_one_right hp
  calc
    yg s*yg t=(yg s*yg t)⁻¹ := hi.symm
    _=yg t*yg s := by rw [mul_inv_rev,yGen_inv,yGen_inv]
private theorem yg_comm {s t : ℕ} (h : Comm4 s t) : yg s*yg t=yg t*yg s := by
  rcases h with h|h
  · exact pair_commute s t h
  · exact (pair_commute t s h).symm
private theorem mul_mul_cancel_of_mul_self {G : Type*} [Group G] {x : G} (h : x*x=1) (z : G) :
    x*(x*z)=z := by rw [←mul_assoc,h,one_mul]
def blk1 : YGroup 4 3 2 := yg 0*yg 1*yg 2
def blk2 : YGroup 4 3 2 := yg 0*yg 5*yg 6
def blk3 : YGroup 4 3 2 := yg 0*yg 8*yg 9
private theorem eval_replicate (g : ℕ → YGroup 4 3 2) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten=(evalWord g w)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.flatten_cons,evalWord_append,ih,pow_succ']
private theorem spider443 : (blk1*blk2*blk3)^10=1 := by
  have h := evalWord_yGen_of_mem (p:=4) (q:=3) (r:=2)
    (w := (List.replicate 10 (spiderWord 4 3)).flatten) (by decide +kernel)
  rw [eval_replicate] at h
  simpa only [spiderWord, evalWord_cons,evalWord_nil,mul_one,blk1,blk2,blk3,mul_assoc] using h
private theorem yg_lcomm {s t : ℕ} (h : Comm4 s t) (z : YGroup 4 3 2) :
    yg s * (yg t * z) = yg t * (yg s * z) := by
  rw [← mul_assoc, yg_comm h, mul_assoc]

private theorem yg_commute_word {s : ℕ} {w : List ℕ} (_hs : s < 10)
    (h : ∀ c ∈ w, Comm4 s c) :
    yg s * evalWord yg w = evalWord yg w * yg s := by
  have hc : Commute (yg s) (evalWord yg w) := by
    revert h
    induction w with
    | nil => intro h; simp only [evalWord_nil]; exact Commute.one_right _
    | cons c w ih =>
      intro h
      rw [evalWord_cons]
      exact (show Commute (yg s) (yg c) from yg_comm (h c List.mem_cons_self)).mul_right
        (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))
  exact hc.eq

private theorem yg_cube : (yg 8 * yg 9)^3 = 1 := by
  have h := evalWord_yGen_of_mem (p := 4) (q := 3) (r := 2)
    (w := [8,9,8,9,8,9]) (by decide +kernel)
  simpa only [evalWord_cons, evalWord_nil, mul_one, pow_three, mul_assoc] using h

private theorem braid_five : yg 8 * (yg 9 * (yg 8 * (yg 9 * yg 8))) = yg 9 := by
  have h := yg_cube
  have h10 := yGen_mul_self 4 3 2 9
  rw [pow_three] at h
  have e : yg 8 * (yg 9 * (yg 8 * (yg 9 * yg 8))) =
      (yg 8 * yg 9 * (yg 8 * yg 9 * (yg 8 * yg 9))) * yg 9 := by
    simp only [mul_assoc, h10, mul_one]
  rw [e, h, one_mul]

private theorem braid_four : yg 8 * (yg 9 * (yg 8 * yg 9)) = yg 9 * yg 8 := by
  have h9 := yGen_mul_self 4 3 2 8
  have e : yg 8 * (yg 9 * (yg 8 * yg 9)) =
      (yg 8 * (yg 9 * (yg 8 * (yg 9 * yg 8)))) * yg 8 := by
    simp only [mul_assoc, h9, mul_one]
  rw [e, braid_five]

private theorem braid_four' (z : YGroup 4 3 2) :
    yg 8 * (yg 9 * (yg 8 * (yg 9 * z))) = yg 9 * (yg 8 * z) := by
  calc yg 8 * (yg 9 * (yg 8 * (yg 9 * z))) = (yg 8 * (yg 9 * (yg 8 * yg 9))) * z := by
        simp only [mul_assoc]
    _ = yg 9 * (yg 8 * z) := by rw [braid_four, mul_assoc]

private theorem spider_flat :
    (yg 0 * yg 1 * yg 2) * (yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9) =
      yg 0 * yg 1 * yg 0 * yg 5 * yg 0 * yg 8 * yg 9 * yg 6 * yg 2 := by
  have h1 : yg 2 * ((yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)) =
      ((yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)) * yg 2 := by
    simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using
      yg_commute_word (s := 2) (w := [0, 5, 6, 0, 8, 9]) (by norm_num) (by decide)
  have h2 : yg 6 * (yg 0 * yg 8 * yg 9) = (yg 0 * yg 8 * yg 9) * yg 6 := by
    simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using
      yg_commute_word (s := 6) (w := [0, 8, 9]) (by norm_num) (by decide)
  calc (yg 0 * yg 1 * yg 2) * (yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)
      = yg 0 * yg 1 * (yg 2 * ((yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9))) := by
        simp only [mul_assoc]
    _ = yg 0 * yg 1 * (((yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)) * yg 2) := by rw [h1]
    _ = yg 0 * yg 1 * (yg 0 * yg 5 * (yg 6 * (yg 0 * yg 8 * yg 9))) * yg 2 := by
        simp only [mul_assoc]
    _ = yg 0 * yg 1 * (yg 0 * yg 5 * ((yg 0 * yg 8 * yg 9) * yg 6)) * yg 2 := by rw [h2]
    _ = yg 0 * yg 1 * yg 0 * yg 5 * yg 0 * yg 8 * yg 9 * yg 6 * yg 2 := by
        simp only [mul_assoc]

@[expose] noncomputable def spiderConj : YGroup 4 3 2 := yg 2 * yg 6 * (yg 8 * yg 9 * yg 8)

theorem spiderConj_mul_self : spiderConj * spiderConj = 1 := by
  have h2 := yGen_mul_self 4 3 2 2
  have h6 := yGen_mul_self 4 3 2 6
  have h9 := yGen_mul_self 4 3 2 8
  have h10 := yGen_mul_self 4 3 2 9
  have hV : (yg 8 * yg 9 * yg 8) * (yg 8 * yg 9 * yg 8) = 1 := by
    simp only [mul_assoc]
    rw [mul_mul_cancel_of_mul_self h9, mul_mul_cancel_of_mul_self h10, h9]
  have c2V : yg 2 * (yg 8 * yg 9 * yg 8) = (yg 8 * yg 9 * yg 8) * yg 2 := by
    simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using
      yg_commute_word (s := 2) (w := [8, 9, 8]) (by norm_num) (by decide)
  have c6V : yg 6 * (yg 8 * yg 9 * yg 8) = (yg 8 * yg 9 * yg 8) * yg 6 := by
    simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using
      yg_commute_word (s := 6) (w := [8, 9, 8]) (by norm_num) (by decide)
  have c26 : yg 2 * yg 6 = yg 6 * yg 2 := yg_comm (by decide)
  have hU : (yg 2 * yg 6) * (yg 2 * yg 6) = 1 := by
    have := (show Commute (yg 6) (yg 2) from c26.symm).mul_mul_mul_comm (yg 2) (yg 6)
    rw [this, h2, h6, mul_one]
  have hUV : Commute (yg 2 * yg 6) (yg 8 * yg 9 * yg 8) :=
    Commute.mul_left (show Commute (yg 2) _ from c2V) (show Commute (yg 6) _ from c6V)
  have := hUV.symm.mul_mul_mul_comm (yg 2 * yg 6) (yg 8 * yg 9 * yg 8)
  unfold spiderConj
  rw [this, hU, hV, mul_one]

theorem spider_swap_conj :
    spiderConj * (blk1 * blk2 * blk3) * spiderConj = (blk2 * blk1 * blk3)⁻¹ := by
  have h2 := yGen_mul_self 4 3 2 2
  have h6 := yGen_mul_self 4 3 2 6
  have hL : spiderConj * ((yg 0 * yg 1 * yg 2) * (yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)) *
      spiderConj = yg 2 * (yg 6 * (yg 9 * (yg 8 * (yg 0 * (yg 1 * (yg 0 * (yg 5 * yg 0))))))) := by
    rw [spider_flat]
    unfold spiderConj
    simp only [mul_assoc]
    rw [mul_mul_cancel_of_mul_self h2, mul_mul_cancel_of_mul_self h6, braid_five]
    rw [yg_comm (s := 0) (t := 9) (by decide), yg_lcomm (s := 5) (t := 9) (by decide),
      yg_lcomm (s := 0) (t := 9) (by decide), yg_lcomm (s := 1) (t := 9) (by decide),
      yg_lcomm (s := 0) (t := 9) (by decide), braid_four']
  have hR : ((yg 0 * yg 5 * yg 6) * (yg 0 * yg 1 * yg 2) * (yg 0 * yg 8 * yg 9))⁻¹ =
      yg 2 * (yg 6 * (yg 9 * (yg 8 * (yg 0 * (yg 1 * (yg 0 * (yg 5 * yg 0))))))) := by
    simp only [mul_inv_rev, yGen_inv, mul_assoc]
    rw [yg_lcomm (s := 0) (t := 2) (by decide), yg_lcomm (s := 8) (t := 2) (by decide),
      yg_lcomm (s := 9) (t := 2) (by decide)]
    rw [yg_lcomm (s := 0) (t := 6) (by decide), yg_lcomm (s := 1) (t := 6) (by decide),
      yg_lcomm (s := 0) (t := 6) (by decide), yg_lcomm (s := 8) (t := 6) (by decide),
      yg_lcomm (s := 9) (t := 6) (by decide)]
  show spiderConj * ((yg 0 * yg 1 * yg 2) * (yg 0 * yg 5 * yg 6) * (yg 0 * yg 8 * yg 9)) *
      spiderConj = ((yg 0 * yg 5 * yg 6) * (yg 0 * yg 1 * yg 2) * (yg 0 * yg 8 * yg 9))⁻¹
  rw [hL, hR]

theorem spider_swap : (blk2 * blk1 * blk3) ^ 10 = 1 := by
  have hg := spiderConj_mul_self
  have hginv : spiderConj⁻¹ = spiderConj := inv_eq_of_mul_eq_one_right hg
  have h1 : blk2 * blk1 * blk3 = (spiderConj * (blk1 * blk2 * blk3) * spiderConj)⁻¹ := by
    rw [spider_swap_conj, inv_inv]
  have h2 : (spiderConj * (blk1 * blk2 * blk3) * spiderConj) ^ 10 =
      spiderConj * (blk1 * blk2 * blk3) ^ 10 * spiderConj := by
    have := conj_pow (a := spiderConj) (b := blk1 * blk2 * blk3) (i := 10)
    rwa [hginv] at this
  rw [h1, inv_pow, h2, spider443, mul_one, hg, inv_one]

end SymmetricSubgroupAsymptotics.Fi23LiteralSpiderSwap
