import OMAStatements.S_mo_491809
import Mathlib

-- Problem: mo-491809
-- Upstream: https://mathoverflow.net/questions/491809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491809
open OMA.S_mo_491809

lemma entry {k} (xs : Fin k → Nat) (i : Fin k) :
    xs i ≤ vecMax xs ∧ xs i ≤ vecSum xs := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [vecMax, vecSum]
    obtain ⟨_|j,h⟩ := i
    · omega
    · have := ih (fun i => xs ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩)
        ⟨j,Nat.lt_of_succ_lt_succ h⟩
      dsimp at this
      omega

lemma vmax {k n} (xs : Fin k → Nat) (h : ∀ i, xs i ≤ n) : vecMax xs ≤ n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [vecMax]; exact max_le (h _) (ih _ fun i => h _)

lemma ht (n : Nat) : StrictMono (fun h => tower h n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change tower i n < tower (i+1) n
  rw [tower]
  exact Nat.lt_two_pow_self

lemma low (h n : Nat) : n ≤ tower h n := (ht n).monotone (Nat.zero_le h)

lemma sq (x : Nat) (hx : 2 ≤ x) : x*x ≤ tower 2 x := by
  have d : x+x ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  calc
    _ ≤ 2^x * 2^x := Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)
    _ = 2^(x+x) := (pow_add ..).symm
    _ ≤ 2^(2^x) := Nat.pow_le_pow_right (by decide) d
    _ = _ := rfl

lemma agg (x b : Nat) (f : Nat → Nat) (hx : 2 ≤ x) (hb : b ≤ x)
    (hf : ∀ i, i < b → f i ≤ x) :
    natSum f b ≤ tower 3 x ∧ natProd f b ≤ tower 3 x := by
  have a : natSum f b ≤ x*b ∧ natProd f b ≤ (2^x)^b := by
    induction b with
    | zero => simp [natSum,natProd]
    | succ b ih =>
      obtain ⟨s,p⟩ := ih (by omega) fun i hi => hf i (by omega)
      rw [natSum,natProd,Nat.mul_succ,pow_succ]
      exact ⟨Nat.add_le_add s (hf b (by omega)), Nat.mul_le_mul p
        ((hf b (by omega)).trans Nat.lt_two_pow_self.le)⟩
  have z := (Nat.mul_le_mul_left x hb).trans (sq x hx)
  refine ⟨a.1.trans (z.trans ((ht x).monotone (by decide : 2 ≤ 3))), a.2.trans ?_⟩
  rw [← pow_mul, tower]
  exact Nat.pow_le_pow_right (by decide) z

lemma joinT (a b n : Nat) : tower a (tower b n) = tower (b+a) n := by
  induction a with
  | zero => rfl
  | succ a ih => rw [tower, ih, ← Nat.add_assoc, tower]

def EB {k} (e : ElemExpr k) := ∃ h, ∀ n : Nat, 2 ≤ n →
  ∀ xs, vecMax xs ≤ n → evalElem e xs ≤ tower h n

lemma both {k} {b : ElemExpr k} {f : ElemExpr (k+1)} (hb : EB b) (hf : EB f) :
    EB (.bsum b f) ∧ EB (.bprod b f) := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := hf
  have aux (n) (hn : 2 ≤ n) (xs) (hs : vecMax xs ≤ n) :
      evalElem (.bsum b f) xs ≤ tower (u+v+3) n ∧
      evalElem (.bprod b f) xs ≤ tower (u+v+3) n := by
    rw [evalElem,evalElem, ← joinT, ← joinT]
    have l := low u n
    apply agg _ _ _ ((hn.trans l).trans (low v _)) ((hu n hn xs hs).trans (low v _))
    intro i hi
    apply hv _ (hn.trans l)
    rw [vecMax]
    exact max_le (hi.le.trans (hu n hn xs hs)) (hs.trans l)
  exact ⟨⟨_, fun n h xs s => (aux n h xs s).1⟩, ⟨_, fun n h xs s => (aux n h xs s).2⟩⟩

lemma elementary {k} (e : ElemExpr k) : EB e := by
  induction e with
  | zero => exact ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | proj i => exact ⟨0, fun _ _ xs h => (entry xs i).1.trans h⟩
  | succ =>
    refine ⟨1, fun n _ xs h => ?_⟩
    rw [evalElem]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ((entry xs _).1.trans h) Nat.lt_two_pow_self)
  | sub =>
    refine ⟨0, fun n _ xs h => ?_⟩
    rw [evalElem]
    exact (Nat.sub_le ..).trans ((entry xs _).1.trans h)
  | add =>
    refine ⟨2, fun n hn xs h => ?_⟩
    rw [evalElem]
    apply le_trans (Nat.add_le_add ((entry xs _).1.trans h) ((entry xs _).1.trans h))
    rw [← two_mul]
    exact (Nat.mul_le_mul_right n hn).trans (sq n hn)
  | mul =>
    refine ⟨2, fun n hn xs h => ?_⟩
    rw [evalElem]
    exact (Nat.mul_le_mul ((entry xs _).1.trans h) ((entry xs _).1.trans h)).trans (sq n hn)
  | comp g fs ig ih =>
    obtain ⟨a,ha⟩ := ig
    unfold EB at ih
    choose b hb using ih
    refine ⟨vecMax b + a, fun n hn xs h => ?_⟩
    rw [evalElem, ← joinT]
    apply ha _ (hn.trans (low _ _))
    exact vmax _ fun i => (hb i n hn xs h).trans ((ht n).monotone (entry b i).1)
  | bsum _ _ ib ih => exact (both ib ih).1
  | bprod _ _ ib ih => exact (both ib ih).2

lemma ae (m n : Nat) : OMA.S_mo_491809.ack m n = _root_.ack m n := by
  induction m generalizing n with
  | zero => rw [OMA.S_mo_491809.ack, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [OMA.S_mo_491809.ack, ih, ack_succ_zero]
    | succ n j => rw [OMA.S_mo_491809.ack, ih, j, ack_succ_succ]

lemma sumBound {k x} (xs : Fin k → Nat) (h : ∀ i, xs i ≤ x) : vecSum xs ≤ k*x := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [vecSum,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _ fun i => h _) (h _)

lemma pr {k} (e : PrimRecExpr k) :
    ∃ m, ∀ xs, evalPR e xs < _root_.ack m (vecSum xs) := by
  induction e with
  | zero => exact ⟨0, fun _ => ack_pos _ _⟩
  | proj i => exact ⟨0, fun xs => lt_of_le_of_lt (entry xs i).2 (lt_ack_right ..)⟩
  | succ =>
    refine ⟨1, fun xs => ?_⟩
    rw [evalPR,ack_one,vecSum]
    omega
  | @comp m k g fs ig ih =>
    obtain ⟨a,ha⟩ := ig
    choose b hb using ih
    let d := m + vecMax b
    refine ⟨max a (d+3)+2, fun xs => ?_⟩
    rw [evalPR]
    apply lt_trans (ha _)
    apply lt_of_le_of_lt _ (ack_ack_lt_ack_max_add_two a (d+3) _)
    apply ack_mono_right
    apply le_trans _ (ack_add_one_sq_lt_ack_add_three d _)
    rw [pow_two]
    apply le_trans (sumBound _ (x := _root_.ack d (vecSum xs)) ?_)
    · exact Nat.mul_le_mul (by have := lt_ack_left d (vecSum xs); unfold d at *; omega)
        (Nat.le_succ _)
    · intro i
      exact (hb i xs).le.trans (ack_mono_left _ ((entry b i).1.trans (Nat.le_add_left ..)))
  | @prec k base step ib is =>
    obtain ⟨a,ha⟩ := ib
    obtain ⟨b,hb⟩ := is
    let d := max a (max b 2 + 2)
    refine ⟨d+1, fun xs => ?_⟩
    let tail : Fin k → Nat := fun i => xs ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
    let F := fun y r => evalPR step (vecCons y (vecCons r tail))
    have aux (n : Nat) : precLoop (evalPR base tail) F n < _root_.ack (d+1) (n+vecSum tail) := by
      induction n with
      | zero =>
        rw [precLoop,zero_add]
        exact (ha tail).trans_le (ack_mono_left _ (by unfold d; omega))
      | succ n ih =>
        rw [precLoop,Nat.succ_add,ack_succ_succ]
        apply lt_of_lt_of_le (hb (vecCons n (vecCons (precLoop (evalPR base tail) F n) tail)))
        apply le_trans _ (ack_mono_left _ (show max b 2 + 2 ≤ d from le_max_right ..))
        apply le_trans _ (ack_ack_lt_ack_max_add_two b 2 _).le
        apply ack_mono_right
        rw [ack_two,vecSum]
        change n + (precLoop (evalPR base tail) F n + vecSum tail) ≤ _
        have := lt_ack_right (d+1) (n+vecSum tail)
        omega
    rw [evalPR,vecSum]
    exact aux _

open PrimRecExpr

def plusE : PrimRecExpr 2 := prec (proj 0) (comp succ (fun _ => proj 1))
def expE : PrimRecExpr 1 :=
  prec (comp succ (fun _ => zero 0)) (comp plusE (fun _ => proj 1))
def towerE : PrimRecExpr 2 := prec (proj 0) (comp expE (fun _ => proj 1))

lemma plusEval (xs : Fin 2 → Nat) : evalPR plusE xs = xs 0 + xs 1 := by
  have aux (n : Nat) : precLoop (xs 1) (fun _ r => r+1) n = n + xs 1 := by
    induction n with
    | zero => simp [precLoop]
    | succ n ih => rw [precLoop,ih,Nat.succ_add]
  exact aux (xs 0)

lemma expEval (xs : Fin 1 → Nat) : evalPR expE xs = 2 ^ xs 0 := by
  have aux (n : Nat) : precLoop 1 (fun _ r => evalPR plusE (fun _ => r)) n = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [precLoop,plusEval,ih,pow_succ,mul_two]
  exact aux (xs 0)

lemma towerEval (k n : Nat) : evalPR towerE (pairVec k n) = tower k n := by
  have aux (i : Nat) : precLoop n (fun _ r => evalPR expE (fun _ => r)) i = tower i n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [precLoop,expEval,ih,tower]
  exact aux k

end OMA.Aux_mo_491809

open OMA.S_mo_491809 OMA.Aux_mo_491809

theorem OMA.solution : type_of% @OMA.S_mo_491809.main := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨towerE,towerEval⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro k e
    obtain ⟨h,hh⟩ := elementary e
    exact ⟨h+1, fun xs => lt_of_le_of_lt (hh _ (by omega) xs (by omega))
      ((ht _ ) (Nat.lt_succ_self h))⟩
  · intro e
    obtain ⟨h,hh⟩ := elementary e
    refine ⟨h+1, fun n hn => ?_⟩
    exact lt_of_le_of_lt (hh (n+2) (by omega) _ (vmax _ fun _ => by omega))
      (ht _ (show h < n from hn))
  · intro k e
    obtain ⟨m,hm⟩ := pr e
    exact ⟨m, fun xs => by rw [ae]; exact hm xs⟩
  · intro e
    obtain ⟨m,hm⟩ := pr e
    refine ⟨m, fun n hn => ?_⟩
    rw [ae]
    exact (hm _).trans_le (ack_le_ack hn (by simp [vecSum]))
  · rintro U P R hp hr ⟨e,he⟩
    have p (t) : P t e = false := by
      cases h : P t e with
      | false => rfl
      | true => have := hp t e h t; rw [he,h] at this; contradiction
    have u (t) : U e e t = false := (he e t).trans (p t)
    refine ⟨e,u,p,fun t => ?_⟩
    cases h : R t e with
    | false => rfl
    | true =>
      obtain ⟨s,hs⟩ := hr t e h
      rw [u] at hs
      contradiction
  · refine ⟨fun c x _ => if c = 0 then decide (x = 1) else decide (2 ≤ c),
      fun _ c => decide (c = 1), fun _ c => decide (2 ≤ c), 0,
      ?_, ?_, ⟨0,1,rfl⟩, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · intro p c h t
      obtain rfl : c = 1 := of_decide_eq_true h
      rfl
    · intro p c h
      have hc : 2 ≤ c := of_decide_eq_true h
      exact ⟨0, by simp [show c ≠ 0 by omega, hc]⟩
    · intro n
      exact ⟨0,n+2,by omega,decide_eq_true (by omega)⟩
