import OMAReductions.R_opg_p_vs_np_R9
import Mathlib

open Computability Turing StateTransition

namespace OMA.R_opg_p_vs_np_R9.H2Proof

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => TM2.Stmt.push k (fun _ => x) (pushList k xs q)

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil =>
    simp [pushList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev liftΓ (tm : FinTM2) : Option tm.K → Type :=
  Option.rec Bool tm.Γ

private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (liftΓ tm) (Option tm.Λ) (tm.σ × Bool)
  | .push k f q => .push (some k) (fun s => f s.1) (liftStmt tm q)
  | .peek k f q => .peek (some k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .pop k f q => .pop (some k) (fun s o => (f s.1 o, s.2)) (liftStmt tm q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun s => some (f s.1))
  | .halt => .goto (fun _ => none)

private def liftStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ∀ k', List (liftΓ tm k')
  | some k => S k
  | none => []

private lemma update_liftStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (xs : List (tm.Γ k)) :
    Function.update (liftStk tm S) (some k) xs =
      liftStk tm (Function.update S k xs) := by
  funext k'
  cases k' with
  | none =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | some j =>
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      dsimp only [liftStk]
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [h])]
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private def postStmt {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (a b : List Bool) : TM2.Stmt (liftΓ c.tm) (Option c.tm.Λ) (c.tm.σ × Bool) :=
  TM2.Stmt.pop (some c.tm.k₁)
    (fun s o => (s.1, match o with | some y => c.outputAlphabet y | none => false))
    (TM2.Stmt.branch (fun s => s.2)
      (pushList none a.reverse (TM2.Stmt.load (fun _ => (c.tm.initialState, false)) TM2.Stmt.halt))
      (pushList none b.reverse (TM2.Stmt.load (fun _ => (c.tm.initialState, false)) TM2.Stmt.halt)))

private abbrev wrapTM {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (a b : List Bool) : FinTM2 where
  K := Option c.tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeOption c.tm.K c.tm.kFin
  k₀ := some c.tm.k₀
  k₁ := none
  Γ := liftΓ c.tm
  Λ := Option c.tm.Λ
  main := some c.tm.main
  ΛFin := @instFintypeOption c.tm.Λ c.tm.ΛFin
  σ := c.tm.σ × Bool
  initialState := (c.tm.initialState, false)
  σFin := @instFintypeProd c.tm.σ Bool c.tm.σFin inferInstance
  Γk₀Fin := c.tm.Γk₀Fin
  m
    | some l => liftStmt c.tm (c.tm.m l)
    | none => postStmt c a b

private def liftCfg {D : List Bool → Bool} (c : TM2ComputableInPolyTime id encodeBool D)
    (a b : List Bool) (cfg : c.tm.Cfg) : (wrapTM c a b).Cfg where
  l := some cfg.l
  var := (cfg.var, false)
  stk := liftStk c.tm cfg.stk

private lemma stepAux_liftStmt {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (a b : List Bool)
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) :
    TM2.stepAux (liftStmt c.tm q) (v, false) (liftStk c.tm S) =
      liftCfg c a b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases hf : f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (a b : List Bool)
    {cfg cfg' : c.tm.Cfg} (h : c.tm.step cfg = some cfg') :
    (wrapTM c a b).step (liftCfg c a b cfg) = some (liftCfg c a b cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt c a b (c.tm.m l) v S)

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_liftCfg {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (a b : List Bool)
    (n : ℕ) {cfg cfg' : c.tm.Cfg}
    (h : (flip bind c.tm.step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM c a b).step)^[n] (some (liftCfg c a b cfg)) =
      some (liftCfg c a b cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind c.tm.step)^[n] (c.tm.step cfg) = some cfg' at h
    cases hstep : c.tm.step cfg with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (wrapTM c a b).step)^[n] ((wrapTM c a b).step (liftCfg c a b cfg)) = _
      rw [step_liftCfg c a b hstep]
      exact ih h

private lemma initList_wrapTM {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (a b : List Bool)
    (s : List (c.tm.Γ c.tm.k₀)) :
    initList (wrapTM c a b) s = liftCfg c a b (initList c.tm s) := by
  simp only [initList, liftCfg]
  congr 1
  funext k'
  cases k' with
  | none => rfl
  | some k =>
    by_cases hk : k = c.tm.k₀
    · subst hk
      dsimp only [liftStk]
      rw [dif_pos rfl, dif_pos rfl]
    · dsimp only [liftStk]
      rw [dif_neg (by simp [hk]), dif_neg hk]

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg hk]

private lemma step_post {D : List Bool → Bool}
    (c : TM2ComputableInPolyTime id encodeBool D) (a b : List Bool) (r : Bool) :
    (wrapTM c a b).step (liftCfg c a b (haltList c.tm [c.outputAlphabet.invFun r])) =
      some (haltList (wrapTM c a b) (if r = true then a else b)) := by
  change some (TM2.stepAux (postStmt c a b) (c.tm.initialState, false)
    (liftStk c.tm (haltList c.tm [c.outputAlphabet.invFun r]).stk)) =
      some (haltList (wrapTM c a b) (if r = true then a else b))
  congr 1
  simp only [postStmt, TM2.stepAux, liftStk, haltList_stk_self, List.head?_cons, List.tail_cons]
  have hr : c.outputAlphabet (c.outputAlphabet.invFun r) = r := c.outputAlphabet.right_inv r
  rw [hr]
  have hempty :
      Function.update (liftStk c.tm (haltList c.tm [c.outputAlphabet.invFun r]).stk)
        (some c.tm.k₁) [] = (fun _ => []) := by
    funext k'
    cases k' with
    | none =>
      rw [Function.update_of_ne (by simp)]
      rfl
    | some k =>
      by_cases hk : k = c.tm.k₁
      · subst hk; rw [Function.update_self]
      · rw [Function.update_of_ne (by simp [hk])]
        exact haltList_stk_ne c.tm _ hk
  rw [hempty]
  cases r with
  | false =>
    simp only [Bool.cond_false, stepAux_pushList, TM2.stepAux, List.reverse_reverse,
      List.append_nil, Bool.false_eq_true, ↓reduceIte]
    dsimp only [haltList]
    congr 1
    funext k'
    cases k' with
    | none =>
      rw [Function.update_self, dif_pos rfl]
      rfl
    | some k =>
      rw [Function.update_of_ne (by simp), dif_neg (by simp)]
  | true =>
    simp only [Bool.cond_true, stepAux_pushList, TM2.stepAux, List.reverse_reverse,
      List.append_nil, ↓reduceIte]
    dsimp only [haltList]
    congr 1
    funext k'
    cases k' with
    | none =>
      rw [Function.update_self, dif_pos rfl]
      rfl
    | some k =>
      rw [Function.update_of_ne (by simp), dif_neg (by simp)]

end OMA.R_opg_p_vs_np_R9.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R9.H2 := by
  intro D ⟨c⟩ a b
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R9.H2Proof.wrapTM c a b
    inputAlphabet := c.inputAlphabet
    outputAlphabet := Equiv.refl Bool
    time := c.time + 1
    outputsFun := fun x => ?_
  }⟩
  have hrun : EvalsToInTime c.tm.step
      (initList c.tm (List.map c.inputAlphabet.invFun (id x)))
      (Option.map (haltList c.tm) (some (List.map c.outputAlphabet.invFun (encodeBool (D x)))))
      (c.time.eval (id x).length) := c.outputsFun x
  refine {
    steps := hrun.steps + 1
    evals_in_steps := ?_
    steps_le_m := ?_
  }
  · have h1 := OMA.R_opg_p_vs_np_R9.H2Proof.iterate_liftCfg c a b hrun.steps hrun.evals_in_steps
    rw [← OMA.R_opg_p_vs_np_R9.H2Proof.initList_wrapTM c a b] at h1
    rw [Function.iterate_succ_apply', h1]
    simp only [flip, Option.bind_eq_bind, Option.bind_some]
    have hout : List.map c.outputAlphabet.invFun (encodeBool (D x)) =
        [c.outputAlphabet.invFun (D x)] := rfl
    rw [hout, OMA.R_opg_p_vs_np_R9.H2Proof.step_post c a b (D x)]
    simp [List.map_id]
  · simpa [Polynomial.eval_add, Polynomial.eval_one] using Nat.add_le_add_right hrun.steps_le_m 1
