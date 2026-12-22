import OMAStatements.S_mo_30588
import Mathlib

-- Problem: mo-30588
-- Upstream: https://mathoverflow.net/questions/30588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_30588
namespace OMA.Aux_mo_30588

variable {g : Nat}

lemma skew (u v : Vec2 g) : sympForm g u v = -sympForm g v u := by
  induction g with
  | zero => rfl
  | succ n ih =>
    simp only [sympForm, sumFin]
    have h := ih (fun i => u i.succ) (fun i => v i.succ)
    unfold sympForm at h
    rw [h]
    ring

lemma alt (u : Vec2 g) : sympForm g u u = 0 := by
  have := skew u u
  omega

lemma lin (u c v : Vec2 g) (a : Int) :
    sympForm g (fun i => ((u i).1 + a * (c i).1, (u i).2 + a * (c i).2)) v =
    sympForm g u v + a * sympForm g c v := by
  induction g with
  | zero => simp [sympForm, sumFin]
  | succ n ih =>
    simp only [sympForm, sumFin]
    have h := ih (fun i => u i.succ) (fun i => c i.succ) (fun i => v i.succ)
    unfold sympForm at h
    rw [h]
    ring

lemma act (u c v : Vec2 g) :
    sympForm g (dehnTwist g c u) v =
    sympForm g u v + sympForm g u c * sympForm g c v := lin u c v _

lemma inv (u c : Vec2 g) : sympForm g (dehnTwistInv g c u) c = sympForm g u c := by
  simp only [dehnTwistInv, sub_eq_add_neg, ← neg_mul, lin, alt, mul_zero, add_zero]

lemma preserve (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v := by
  rw [act, skew u, act, skew c (dehnTwist g c v), act, alt, skew v u, skew c u]
  ring

lemma point (c v : Vec2 g) (i : Fin g) : dehnTwist g c v i =
    ((v i).1 + sympForm g v c * (c i).1, (v i).2 + sympForm g v c * (c i).2) := rfl

lemma laws (c d v : Vec2 g) :
    (sympForm g c d = 0 →
      dehnTwist g c (dehnTwist g d v) = dehnTwist g d (dehnTwist g c v)) ∧
    (sympForm g c d * sympForm g c d = 1 →
      dehnTwist g c (dehnTwist g d (dehnTwist g c v)) =
      dehnTwist g d (dehnTwist g c (dehnTwist g d v))) := by
  constructor
  · intro h
    funext i
    apply Prod.ext <;> simp only [dehnTwist, lin, skew d c, h] <;> ring
  · intro h
    have hh : sympForm g c d = 1 ∨ sympForm g c d = -1 := by
      exact sq_eq_one_iff.mp (by rw [sq, h])
    funext i
    apply Prod.ext <;> simp only [point, act, alt, skew d c] <;>
      rcases hh with e | e <;> rw [e] <;> ring

lemma basic (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v ∧
    dehnTwistInv g c (dehnTwist g c v) = v ∧
    dehnTwist g c (dehnTwistInv g c v) = v := by
  refine ⟨preserve c u v, ?_, ?_⟩
  · funext i
    simp [dehnTwistInv, point, act, alt]
  · funext i
    rw [point, inv]
    simp [dehnTwistInv]

lemma words (w : List (Vec2 g)) (u v : Vec2 g) :
    sympForm g (applyWord g w u) (applyWord g w v) = sympForm g u v := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [applyWord, applyWord, preserve, ih]

lemma t1_0_0 (v : Vec2 1) : dehnTwist 1 g1A v 0 = ((v 0).1 - (v 0).2, (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g1A, Fin.succ]; ring

lemma t1_1_0 (v : Vec2 1) : dehnTwist 1 g1B v 0 = ((v 0).1, (v 0).1 + (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g1B, Fin.succ]; ring

lemma w1_0_0 (v : Vec2 1) : applyWord 1 [g1A, g1B] v 0 = (- (v 0).2, (v 0).1 + (v 0).2) := by
  apply Prod.ext <;> simp only [applyWord, t1_0_0, t1_1_0]; ring

lemma order1_0 : HasExactWordOrder 1 [g1A, g1B] 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i; apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, iterWord, w1_0_0] <;> ring
  · intro k hk hd h
    have e := congrFun (h g1A) 0
    interval_cases k <;> norm_num [iterWord, w1_0_0, g1A] at e

lemma w1_1_0 (v : Vec2 1) : applyWord 1 [g1A, g1B, g1A] v 0 = (- (v 0).2, (v 0).1) := by
  apply Prod.ext <;> simp only [applyWord, t1_0_0, t1_1_0] <;> ring

lemma order1_1 : HasExactWordOrder 1 [g1A, g1B, g1A] 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i; apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, iterWord, w1_1_0] <;> ring
  · intro k hk hd h
    have e := congrFun (h g1A) 0
    interval_cases k <;> norm_num [iterWord, w1_1_0, g1A] at e

lemma w1_2_0 (v : Vec2 1) : applyWord 1 [g1A, g1B, g1A, g1B] v 0 = (- (v 0).1 - (v 0).2, (v 0).1) := by
  apply Prod.ext <;> simp only [applyWord, t1_0_0, t1_1_0] <;> ring

lemma order1_2 : HasExactWordOrder 1 [g1A, g1B, g1A, g1B] 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i; apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, iterWord, w1_2_0] <;> ring
  · intro k hk hd h
    have e := congrFun (h g1A) 0
    interval_cases k <;> norm_num [iterWord, w1_2_0, g1A] at e

lemma w1_3_0 (v : Vec2 1) : applyWord 1 [g1A, g1B, g1A, g1B, g1A, g1B] v 0 = (- (v 0).1, - (v 0).2) := by
  apply Prod.ext <;> simp only [applyWord, t1_0_0, t1_1_0] <;> ring

lemma order1_3 : HasExactWordOrder 1 [g1A, g1B, g1A, g1B, g1A, g1B] 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i; apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, iterWord, w1_3_0] <;> ring
  · intro k hk hd h
    have e := congrFun (h g1A) 0
    interval_cases k; norm_num [iterWord, w1_3_0, g1A] at e

lemma t2_0_0 (v : Vec2 2) : dehnTwist 2 g2C1 v 0 = ((v 0).1 - (v 0).2, (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C1, Fin.succ]; ring

lemma t2_0_1 (v : Vec2 2) : dehnTwist 2 g2C1 v 1 = ((v 1).1, (v 1).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C1, Fin.succ]

lemma t2_1_0 (v : Vec2 2) : dehnTwist 2 g2C2 v 0 = ((v 0).1, (v 0).1 + (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C2, Fin.succ]; ring

lemma t2_1_1 (v : Vec2 2) : dehnTwist 2 g2C2 v 1 = ((v 1).1, (v 1).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C2, Fin.succ]

lemma t2_2_0 (v : Vec2 2) : dehnTwist 2 g2C3 v 0 = ((v 0).1 - (v 0).2 + (v 1).2, (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C3, Fin.succ]; ring

lemma t2_2_1 (v : Vec2 2) : dehnTwist 2 g2C3 v 1 = ((v 0).2 + (v 1).1 - (v 1).2, (v 1).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C3, Fin.succ]; ring

lemma t2_3_0 (v : Vec2 2) : dehnTwist 2 g2C4 v 0 = ((v 0).1, (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C4, Fin.succ]

lemma t2_3_1 (v : Vec2 2) : dehnTwist 2 g2C4 v 1 = ((v 1).1, (v 1).1 + (v 1).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C4, Fin.succ]; ring

lemma t2_4_0 (v : Vec2 2) : dehnTwist 2 g2C5 v 0 = ((v 0).1, (v 0).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C5, Fin.succ]

lemma t2_4_1 (v : Vec2 2) : dehnTwist 2 g2C5 v 1 = ((v 1).1 - (v 1).2, (v 1).2) := by
  apply Prod.ext <;> norm_num [dehnTwist, sympForm, sumFin, g2C5, Fin.succ]; ring

lemma w2_0_0 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4] v 0 = (- (v 0).2, (v 0).1 + (v 1).1 + (v 1).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_1_0, t2_2_0, t2_3_0, t2_3_1] <;> ring

lemma w2_0_1 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4] v 1 = ((v 0).2 - (v 1).2, (v 1).1 + (v 1).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_1, t2_1_1, t2_2_1, t2_3_0, t2_3_1]; ring

lemma order2_0 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4] 10 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_0_0, w2_0_1] <;> ring
  · intro k hk hd h
    have e := congrFun (h g2C1) 0
    have f := congrFun (h g2C1) 1
    interval_cases k <;> norm_num [iterWord, w2_0_0, w2_0_1, g2C1] at e
    norm_num [iterWord, w2_0_0, w2_0_1, g2C1] at f

lemma w2_1_0 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] v 0 = (- (v 0).2, (v 0).1 + (v 1).1) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_1_0, t2_2_0, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma w2_1_1 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] v 1 = ((v 0).2 - (v 1).2, (v 1).1) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_1, t2_1_1, t2_2_1, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma order2_1 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_1_0, w2_1_1] <;> ring
  · intro k hk hd h
    have e := congrFun (h g2C1) 0
    interval_cases k <;> norm_num [iterWord, w2_1_0, w2_1_1, g2C1] at e

lemma w2_2_0 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] v 0 = (- (v 0).1 - (v 1).1 - (v 1).2, (v 1).1) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1] <;> ring

lemma w2_2_1 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] v 1 = ((v 0).1, (v 0).2 + (v 1).1) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1] <;> ring

lemma order2_2 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] 5 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_2_0, w2_2_1] <;> ring
  · intro k hk hd h
    have e := congrFun (h g2C1) 0
    interval_cases k <;> norm_num [iterWord, w2_2_0, w2_2_1, g2C1] at e

lemma w2_3_0 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] v 0 = (- (v 0).1 - (v 1).1, - (v 1).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma w2_3_1 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] v 1 = ((v 0).1, (v 0).2 - (v 1).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma order2_3 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_3_0, w2_3_1] <;> ring
  · intro k hk hd h
    have e := congrFun (h g2C1) 0
    interval_cases k <;> norm_num [iterWord, w2_3_0, w2_3_1, g2C1] at e

lemma w2_4_0 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v 0 = (- (v 0).1, - (v 0).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma w2_4_1 (v : Vec2 2) : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v 1 = (- (v 1).1, - (v 1).2) := by
  apply Prod.ext <;> simp only [applyWord, t2_0_0, t2_0_1, t2_1_0, t2_1_1, t2_2_0, t2_2_1, t2_3_0, t2_3_1, t2_4_0, t2_4_1] <;> ring

lemma order2_4 : HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_4_0, w2_4_1] <;> ring
  · intro k hk hd h
    have e := congrFun (h g2C1) 0
    interval_cases k; norm_num [iterWord, w2_4_0, w2_4_1, g2C1] at e

end OMA.Aux_mo_30588

open OMA.Aux_mo_30588

theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  refine ⟨fun _ => basic, fun _ => laws, fun _ => words,
    ⟨by decide, order1_0, order1_1, order1_2, order1_3, ?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    order2_0, order2_1, order2_2, order2_3, order2_4, ?_, ?_, ?_⟩
  · intro v
    funext i
    fin_cases i
    apply Prod.ext <;> simp only [Fin.isValue, Fin.zero_eta, iterWord, w1_0_0, vecNeg] <;> ring
  · intro v
    funext i
    fin_cases i
    simp [iterWord, w1_1_0, vecNeg]
  · intro v
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, iterWord, w2_0_0, w2_0_1, vecNeg] <;> ring
  · intro h
    have e := congrFun h 0
    norm_num [iterWord, w2_1_0, w2_1_1, vecNeg, g2C1] at e
  · intro v
    funext i
    fin_cases i <;> simp [w2_4_0, w2_4_1, vecNeg]
