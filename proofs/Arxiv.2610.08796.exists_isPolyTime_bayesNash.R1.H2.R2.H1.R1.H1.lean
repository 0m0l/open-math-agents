import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H2_R2_H1_R1
import Mathlib

/-!
# Bounded perturbation and exact rounding for rational linear inequalities
-/

-- The finite-stack polynomial-time combinators and integer and rational arithmetic are
-- from the proof of Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H2.
namespace PolyTimeLib


open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

/- ### 1. Composition `x ↦ g (f x)` -/

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 2. Pairing with identity `x ↦ (x, f x)` -/

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 3. `Prod.fst` and `dropFirst : ((x, u), v) ↦ (u, v)` -/

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst

/- ### 4. Basic encoding lemmas, `snd`, `const`, `ite`, `singleton`, `append` -/

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]

lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega

private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/- ### 5. Bounded contextual list fold `isPolyTime_foldlCtx` and list combinators -/

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)

private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)

private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

/- ### 6. Canonical little-endian binary encoding of `ℕ` and arithmetic combinators -/

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h

lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih

lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)

private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega

private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h

private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]

private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])

lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm

lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega

lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega

lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring

private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys

private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)

private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec

private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]

private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)

private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega

theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/- #### 6b. `bitsMSB` and `isPolyTime_mulNat` -/

private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)

private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0

private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]

private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega

private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)

theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp

/- #### 6c. `isPolyTime_leNat`, `divMaxPow2`, `padicValNat 2`, and `modOneNat` -/

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/- #### 6d. `listSum`, `listLength`, unary `pow2`, and binary-search `Nat.sqrt` -/

private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m

private lemma bitEncode_replicate_true (m : ℕ) :
    bitEncode (List.replicate m true) = unaryBlocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitEncode_cons, ih]
    rfl

private abbrev unarySuccTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))

private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma unarySucc_eval (xs : List Bool) (k : ℕ) :
    (flip bind unarySuccTM.step)^[xs.length + 1] (some (mkUSCfg (some ()) xs (unaryBlocks k))) =
      some (mkUSCfg none [] (unaryBlocks (xs.length + 1 + k))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Nat.add_comm 1 k, unaryBlocks, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : unarySuccTM.step (mkUSCfg (some ()) (b :: xs) (unaryBlocks k)) =
        some (mkUSCfg (some ()) xs (unaryBlocks (k + 1))) := by
      change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, unaryBlocks, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : xs.length + 1 + (k + 1) = xs.length + 1 + 1 + k := by omega
    rw [heq]

theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  refine ⟨{
    tm := unarySuccTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_
  }⟩
  let L := bitEncode x
  change TM2OutputsInTime unarySuccTM (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate (L.length + 1) true))))
    ((Polynomial.X + Polynomial.C 1).eval L.length)
  rw [bitEncode_replicate_true]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unarySuccTM L = mkUSCfg (some ()) L (unaryBlocks 0) := rfl
  have hhalt : mkUSCfg none [] (unaryBlocks (L.length + 1)) =
      haltList unarySuccTM (unaryBlocks (L.length + 1)) := by
    dsimp [haltList, mkUSCfg, unarySuccTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := unarySucc_eval L 0
  rw [Nat.add_zero, ← hinit, hhalt] at hp
  refine ⟨⟨L.length + 1, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]

private abbrev pow2LenTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma pow2Len_p1 (us : List Bool) (k : ℕ) :
    (flip bind pow2LenTM.step)^[us.length + 1]
      (some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate k false ++ [true]))) =
      some (mkPow2Cfg none [] (List.replicate (us.length + k) false ++ [true])) := by
  induction us generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [pow2LenTM, bitEncode_nil, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | cons b us ih =>
    have hstep : pow2LenTM.step
        (mkPow2Cfg (some 1) (bitEncode (b :: us)) (List.replicate k false ++ [true])) =
        some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate (k + 1) false ++ [true])) := by
      change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      have hcons : bitEncode (b :: us) = true :: b :: false :: bitEncode us := rfl
      rw [hcons]
      simp only [pow2LenTM, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, List.replicate_succ,
        List.cons_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : us.length + (k + 1) = us.length + 1 + k := by omega
    rw [heq]

theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  refine ⟨{
    tm := pow2LenTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun us => ?_
  }⟩
  let U := bitEncode us
  change TM2OutputsInTime pow2LenTM (List.map (Equiv.refl Bool).invFun U)
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (2 ^ us.length))))
    ((Polynomial.X + Polynomial.C 2).eval U.length)
  rw [encodeNat_two_pow]
  simp only [Equiv.refl, List.map_id]
  have hp0 : (flip bind pow2LenTM.step)^[1] (some (initList pow2LenTM U)) =
      some (mkPow2Cfg (some 1) U (List.replicate 0 false ++ [true])) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m (initList pow2LenTM U) = _
    simp [pow2LenTM, initList, TM2.step, TM2.stepAux]
    dsimp [mkPow2Cfg]; congr 1; congr 1; funext i; fin_cases i <;> simp
  have hp1 := pow2Len_p1 us 0
  have hhalt : mkPow2Cfg none [] (List.replicate us.length false ++ [true]) =
      haltList pow2LenTM (List.replicate us.length false ++ [true]) := by
    dsimp [haltList, mkPow2Cfg, pow2LenTM]; congr 1; funext i; fin_cases i <;> rfl
  simp only [add_zero] at hp1
  rw [hhalt] at hp1
  let eAll := EvalsTo.trans pow2LenTM.step _ _ _ ⟨1, hp0⟩ ⟨us.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen : us.length ≤ U.length := list_length_le_bitEncode_length us
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma replicate_flatMap_replicate (a b : ℕ) :
    (List.replicate a true).flatMap (fun _ => List.replicate b true) =
      List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]

theorem isPolyTime_unaryPowSucc {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one] using (isPolyTime_unaryBitLenSucc (α := α))
  | succ d ih =>
    have hBase : IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) :=
      isPolyTime_unaryBitLenSucc
    have hMul := isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair ih hBase) isPolyTime_distribRight)
      (isPolyTime_flatMap isPolyTime_fst)
    have heq : (fun x : α =>
        ((List.replicate ((bitEncode x).length + 1) true).map (fun b =>
          (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true, b))).flatMap Prod.fst) =
        (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 2)) true) := by
      funext x
      rw [List.flatMap_map, replicate_flatMap_replicate]
      congr 1; ring
    exact heq ▸ hMul

theorem isPolyTime_pow2BitLenPow {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
  have h1 := isPolyTime_comp (isPolyTime_unaryPowSucc (α := α) d) isPolyTime_pow2Len
  have heq : (fun x : α =>
      2 ^ (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true).length) =
      (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
    funext x; rw [List.length_replicate]
  exact heq ▸ h1

/- #### 6e. Binary-search `isPolyTime_sqrtNat` -/

def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k

private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega

private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith

theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp


end PolyTimeLib

namespace PolyTimeRatLib

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib

/- ### 1. Transport and context combinators -/

theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout

theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout

theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1

/- ### 3. `ℕ` subtraction, division, modulo, and GCD -/

lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega

private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r

private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega

private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]

private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr

private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl

private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]

private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)

private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)

theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    isPolyTime_comp
      (isPolyTime_pair hPb
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (isPolyTime_pair hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_fst

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_snd

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)

private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl

private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]

private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩

private lemma euclidStep_two_steps_mod {x y : ℕ} (_hx : 0 < x) (hy : 0 < y) (hle : y ≤ x) :
    2 * (y * (x % y)) < x * y := by
  have h1 : x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
  have hdiv : 1 ≤ x / y := Nat.div_pos hle hy
  have h2 : y + x % y ≤ x := by
    calc y + x % y = y * 1 + x % y := by ring
      _ ≤ y * (x / y) + x % y := Nat.add_le_add_right (Nat.mul_le_mul_left y hdiv) _
      _ = x := h1.symm
  have hmod : x % y < y := Nat.mod_lt x hy
  have hlt : 2 * (x % y) < x := by omega
  calc 2 * (y * (x % y)) = (2 * (x % y)) * y := by ring
    _ < x * y := Nat.mul_lt_mul_of_pos_right hlt hy

private lemma foldl_euclidStep_zero_of_pos (t : ℕ) (xs : List Bool) (x y : ℕ)
    (_hx : 0 < x) (hlt : 2 * x * y < 2 ^ t) (hlen : 2 * t ≤ xs.length) :
    (xs.foldl euclidStep (x, y)).2 = 0 := by
  induction t generalizing xs x y with
  | zero =>
    simp only [Nat.pow_zero] at hlt
    have hy0 : y = 0 := by nlinarith
    subst hy0
    clear hlt hlen _hx
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      simp only [List.foldl_cons, euclidStep_zero]
      exact ih
  | succ t ih =>
    rcases eq_or_ne y 0 with rfl | hy0
    · clear hlt hlen _hx
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        simp only [List.foldl_cons, euclidStep_zero]
        exact ih
    · have hy : 0 < y := Nat.pos_of_ne_zero hy0
      have hx : 0 < x := _hx
      rcases xs with _ | ⟨c1, _ | ⟨c2, xs⟩⟩
      · simp at hlen
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      simp only [List.foldl_cons]
      have hlen' : 2 * t ≤ xs.length := by simp only [List.length_cons] at hlen; omega
      by_cases hle : y ≤ x
      · have hmod := euclidStep_two_steps_mod hx hy hle
        rw [euclidStep_pos hy0 c1]
        by_cases hm0 : x % y = 0
        · rw [hm0, euclidStep_zero]
          clear ih hlt hlen hlen' hmod
          induction xs with
          | nil => rfl
          | cons c xs ihs => simp only [List.foldl_cons, euclidStep_zero]; exact ihs
        · have hmpos : 0 < x % y := Nat.pos_of_ne_zero hm0
          rw [euclidStep_pos hm0 c2]
          have hlt2 : 2 * (x % y) * (y % (x % y)) < 2 ^ t := by
            have h1 : y % (x % y) < y := lt_trans (Nat.mod_lt y hmpos) (Nat.mod_lt x hy)
            have h2 : (x % y) * (y % (x % y)) < (x % y) * y :=
              Nat.mul_lt_mul_of_pos_left h1 hmpos
            have h3 : 2 * ((x % y) * (y % (x % y))) < x * y := by
              calc 2 * ((x % y) * (y % (x % y))) < 2 * ((x % y) * y) := by omega
                _ = 2 * (y * (x % y)) := by ring
                _ < x * y := hmod
            have h4 : 2 * (x * y) < 2 * 2 ^ t := by
              calc 2 * (x * y) = 2 * x * y := by ring
                _ < 2 ^ (t + 1) := hlt
                _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
            calc 2 * (x % y) * (y % (x % y)) = 2 * ((x % y) * (y % (x % y))) := by ring
              _ < 2 ^ t := by omega
          exact ih xs (x % y) (y % (x % y)) hmpos hlt2 hlen'
      · have hxy : x < y := Nat.lt_of_not_ge hle
        have hx0 : x ≠ 0 := Nat.ne_of_gt hx
        rw [euclidStep_pos hy0 c1, Nat.mod_eq_of_lt hxy, euclidStep_pos hx0 c2]
        have hmod := euclidStep_two_steps_mod hy hx (le_of_lt hxy)
        have hlt2 : 2 * x * (y % x) < 2 ^ t := by
          have h3 : 2 * (x * (y % x)) < x * y := by
            calc 2 * (x * (y % x)) < y * x := hmod
              _ = x * y := by ring
          have h4 : 2 * (x * y) < 2 * 2 ^ t := by
            calc 2 * (x * y) = 2 * x * y := by ring
              _ < 2 ^ (t + 1) := hlt
              _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
          calc 2 * x * (y % x) = 2 * (x * (y % x)) := by ring
            _ < 2 ^ t := by omega
        exact ih xs x (y % x) hx hlt2 hlen'

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      rcases eq_or_ne b 0 with rfl | hb0
      · clear hinv
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp only [List.foldl_cons, euclidStep, decide_true, ↓reduceIte]; exact ih
      · rcases eq_or_ne a 0 with rfl | ha0
        · have hne : xs ≠ [] := by simp [xs, uFn]
          rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hxs⟩
          rw [hxs, List.foldl_cons]
          have hstep : euclidStep (0, b) hd = (b, 0) := by simp [euclidStep, hb0]
          rw [hstep]
          clear hinv hxs hne hstep
          induction tl with
          | nil => rfl
          | cons _ tl ih => simp only [List.foldl_cons, euclidStep_zero]; exact ih
        · have ha : 0 < a := Nat.pos_of_ne_zero ha0
          have ha_lt := ofBitsLE_lt_two_pow (encodeNat a)
          have hb_lt := ofBitsLE_lt_two_pow (encodeNat b)
          rw [ofBitsLE_encodeNat] at ha_lt hb_lt
          have hmul : 2 * a * b < 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
            calc 2 * a * b = 2 * (a * b) := by ring
              _ < 2 * (2 ^ (encodeNat a).length * 2 ^ (encodeNat b).length) := by
                  have hprod := Nat.mul_lt_mul'' ha_lt hb_lt; omega
              _ = 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
                  rw [Nat.pow_add, Nat.pow_succ]; ring
          have hlen : 2 * ((encodeNat a).length + (encodeNat b).length + 1) ≤ xs.length := by
            simp only [xs, uFn, List.length_append, List.length_replicate, bitEncode_pair,
              length_delimit, bitEncode_nat_eq]
            omega
          exact foldl_euclidStep_zero_of_pos ((encodeNat a).length + (encodeNat b).length + 1)
            xs a b ha hmul hlen
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

/- ### 4. `ℤ` arithmetic combinators -/

theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega

theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega

theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]

theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat))
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1

theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt))
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1

theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := isPolyTime_comp (isPolyTime_pair haPos hbPos) isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := isPolyTime_comp (isPolyTime_pair haNeg hbNeg) isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := isPolyTime_comp (isPolyTime_pair haPos hbNeg) isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := isPolyTime_comp (isPolyTime_pair haNeg hbPos) isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    isPolyTime_comp (isPolyTime_pair hPP hNN) isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    isPolyTime_comp (isPolyTime_pair hPN hNP) isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1

theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_intToNat isPolyTime_intNegToNat) isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1

/- ### 5. `ℚ` arithmetic combinators -/

theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp

theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat

theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp

private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  intro g qNum qDen
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right z.natAbs hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right z.natAbs d
  have hg_dvd_z : g ∣ z.natAbs := Nat.gcd_dvd_left z.natAbs d
  have hqDen_nz : qDen ≠ 0 := by
    have hle : g ≤ d := Nat.le_of_dvd hd_pos hg_dvd_d
    exact Nat.ne_of_gt (Nat.div_pos hle hg_pos)
  have hqNum_abs : qNum.natAbs = z.natAbs / g := by
    dsimp only [qNum]
    split_ifs with h0
    · rw [Int.natAbs_natCast]
      congr 1; omega
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      congr 1; omega
  have hcop : qNum.natAbs.Coprime qDen := by
    rw [hqNum_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨qNum, qDen, hqDen_nz, hcop⟩
  have hcross : qNum * (d : ℤ) = z * (qDen : ℤ) := by
    have h1 : (qDen : ℤ) * (g : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_d
    have h2 : qNum * (g : ℤ) = z := by
      dsimp only [qNum]
      split_ifs with h0
      · have hzdvd : g ∣ z.toNat := by
          have : z.natAbs = z.toNat := by omega
          rwa [← this]
        have hmul : (z.toNat / g : ℕ) * g = z.toNat := Nat.div_mul_cancel hzdvd
        have hmulz : ((z.toNat / g : ℕ) : ℤ) * (g : ℤ) = (z.toNat : ℤ) := by exact_mod_cast hmul
        omega
      · have hzdvd : g ∣ (-z).toNat := by
          have : z.natAbs = (-z).toNat := by omega
          rwa [← this]
        have hmul : ((-z).toNat / g : ℕ) * g = (-z).toNat := Nat.div_mul_cancel hzdvd
        have hmulz : (((-z).toNat / g : ℕ) : ℤ) * (g : ℤ) = ((-z).toNat : ℤ) := by exact_mod_cast hmul
        calc -((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ) = -(((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ)) := by ring
          _ = -((-z).toNat : ℤ) := by rw [hmulz]
          _ = z := by omega
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    apply mul_right_cancel₀ hg_ne
    calc qNum * (d : ℤ) * (g : ℤ) = (qNum * (g : ℤ)) * (d : ℤ) := by ring
      _ = z * ((qDen : ℤ) * (g : ℤ)) := by rw [h2, h1]
      _ = z * (qDen : ℤ) * (g : ℤ) := by ring
  have hq_eq : (z : ℚ) / (d : ℚ) = q := by
    have hqd_eq : (q : ℚ) = (qNum : ℚ) / (qDen : ℚ) := (Rat.num_div_den q).symm
    rw [hqd_eq]
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hqDen_q : (qDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqDen_nz
    rw [div_eq_div_iff hd_q hqDen_q]
    have hcross_q : (z : ℚ) * (qDen : ℚ) = (qNum : ℚ) * (d : ℚ) := by
      exact_mod_cast hcross.symm
    exact hcross_q
  rw [hq_eq]
  exact ⟨rfl, rfl⟩

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd)
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn)
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn)
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd hgFn) isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]

theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hAnum hBnum) isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
      isPolyTime_mulNat
  have h1 := isPolyTime_comp (isPolyTime_pair hNum hDen) isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1

private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith

theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']

private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

end PolyTimeRatLib

namespace KintaliPolyExt

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib PolyTimeRatLib

theorem isPolyTime_addRat : IsPolyTime (fun p : ℚ × ℚ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => p.1 - (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat))
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1

end KintaliPolyExt

namespace OMA.LPExactRounding

open ComplexityTheory BitstringEncoding Computability BigOperators
open PolyTimeLib PolyTimeRatLib KintaliPolyExt

private abbrev Row := List ℚ × ℚ
private abbrev Input := List Bool × List Row
private abbrev Output := Input × (ℚ × ℚ)

private def size (z : Input) : ℕ := (bitEncode z).length + 1
private def magnitude (z : Input) : ℕ := 2 ^ (size z ^ 6)
private def precisionDen (z : Input) : ℕ := 2 ^ (size z ^ 14)
private def precision (z : Input) : ℚ := 1 / (precisionDen z : ℚ)
private def radius (z : Input) : ℚ := (magnitude z : ℚ) + 1
private def boxWidth (z : Input) : ℚ := precision z / magnitude z

private def rowDot (n : ℕ) (a x : List ℚ) : ℚ :=
  ∑ j : Fin n, a[j.val]?.getD 0 * x[j.val]?.getD 0

private def normalize (n : ℕ) (a : List ℚ) : List ℚ :=
  (List.range n).map fun j => a[j]?.getD 0

private def perturb (z : Input) : Output :=
  ((z.1, z.2.map fun r => (normalize z.1.length r.1, r.2 + precision z)),
    (boxWidth z, radius z))

private lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp hf isPolyTime_fst

private lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp hf isPolyTime_snd

private lemma normalize_poly :
    IsPolyTime (fun p : List Bool × List ℚ => normalize p.1.length p.2) := by
  have hidx : IsPolyTime (fun p : List Bool × List ℚ => List.range p.1.length) :=
    isPolyTime_comp (β := List Bool) isPolyTime_fst isPolyTime_listIndices
  have h : IsPolyTime (id : ((List Bool × List ℚ) × ℕ) → _) := isPolyTime_id
  have hg := isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst h)) (pt_snd h))
    (isPolyTime_listGetD (0 : ℚ))
  exact isPolyTime_mapCtx hidx hg

private lemma reciprocal_nat_poly : IsPolyTime (fun n : ℕ => 1 / (n : ℚ)) := by
  have h := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (α := ℕ) (1 : ℤ)) isPolyTime_id)
    isPolyTime_divIntRat
  simpa only [id, Int.cast_one] using h

private lemma perturb_poly : IsPolyTime perturb := by
  have hmag : IsPolyTime magnitude := by
    change IsPolyTime (fun z : Input => 2 ^ (((bitEncode z).length + 1) ^ 6))
    exact isPolyTime_pow2BitLenPow (α := Input) 5
  have hden : IsPolyTime precisionDen := by
    change IsPolyTime (fun z : Input => 2 ^ (((bitEncode z).length + 1) ^ 14))
    exact isPolyTime_pow2BitLenPow (α := Input) 13
  have hp : IsPolyTime precision := by
    have h := isPolyTime_comp hden reciprocal_nat_poly
    exact h
  have hwidth : IsPolyTime boxWidth := by
    have h := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair hden hmag) isPolyTime_mulNat)
      reciprocal_nat_poly
    change IsPolyTime (fun z : Input => (1 / (precisionDen z : ℚ)) / (magnitude z : ℚ))
    simpa only [Nat.cast_mul, div_div] using h
  have hrad : IsPolyTime radius := by
    have h := isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp hmag isPolyTime_natToRat) (isPolyTime_const (1 : ℚ)))
      isPolyTime_addRat
    exact h
  have h : IsPolyTime (id : Input × Row → _) := isPolyTime_id
  have hrow :
      IsPolyTime (fun p : Input × Row =>
        (normalize p.1.1.length p.2.1, p.2.2 + precision p.1)) := by
    have hpair := isPolyTime_pair
      (isPolyTime_comp (isPolyTime_pair (pt_fst (pt_fst h)) (pt_fst (pt_snd h))) normalize_poly)
      (isPolyTime_comp
        (isPolyTime_pair (pt_snd (pt_snd h)) (isPolyTime_comp (pt_fst h) hp))
        isPolyTime_addRat)
    exact hpair
  have hout := isPolyTime_pair
    (isPolyTime_pair (isPolyTime_fst (α := List Bool) (β := List Row))
      (isPolyTime_mapCtx isPolyTime_snd hrow)) (isPolyTime_pair hwidth hrad)
  exact hout

-- The tight-basis argument and binary encoding bounds are adapted from
-- Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H2.

private lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma det_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (B : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ Nat.factorial k * B ^ k := by
    rw [Matrix.det_apply]
    calc (∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π • ∏ r : Fin k, M (π r) r).natAbs
        ≤ ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π • ∏ r : Fin k, M (π r) r).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _π : Equiv.Perm (Fin k), B ^ k := by
            refine Finset.sum_le_sum fun π _ => ?_
            have hsign : (Equiv.Perm.sign π • ∏ r : Fin k, M (π r) r).natAbs =
                (∏ r : Fin k, M (π r) r).natAbs := by
              rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
            rw [hsign, natAbs_finset_prod]
            calc ∏ r : Fin k, (M (π r) r).natAbs
                ≤ ∏ _r : Fin k, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
                    (fun r _ => hM (π r) r)
              _ = B ^ k := by simp
      _ = Nat.factorial k * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- A coordinate minimum on a bounded integer polyhedron has a nonsingular tight basis. -/
private lemma polytope_min_basis {ι : Type} [Fintype ι] {k : ℕ} (A : Matrix ι (Fin k) ℤ) (b : ι → ℤ)
    (coord : Fin k) (R : ℝ)
    (hP_ne : ∃ x : Fin k → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ))
    (hP_bdd : ∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → ∀ j, |x j| ≤ R) :
    ∃ (xQ : Fin k → ℚ) (σ : Fin k → ι),
      (∀ i, ∑ j, (A i j : ℚ) * xQ j ≤ (b i : ℚ)) ∧
      (∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → (xQ coord : ℝ) ≤ x coord) ∧
      (∀ r, ∑ j, (A (σ r) j : ℚ) * xQ j = (b (σ r) : ℚ)) ∧
      (A.submatrix σ id).det ≠ 0 ∧
      (∀ j, xQ j = Rat.divInt ((A.submatrix σ id).cramer (b ∘ σ) j) (A.submatrix σ id).det) := by
  classical
  let P : Set (Fin k → ℝ) := {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}
  have hP_comp : IsCompact P := by
    have hBox : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : P ⊆ Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R := fun x hx j _ =>
      abs_le.mp (hP_bdd x hx j)
    have hclosed : IsClosed P := by
      have heq : P = ⋂ i : ι, {x : Fin k → ℝ | ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
        ext x; simp [P]
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
    exact hBox.of_isClosed_subset hclosed hsub
  obtain ⟨x0, hx0P, hx0min⟩ := hP_comp.exists_isMinOn hP_ne (continuous_apply coord).continuousOn
  let Mval : ℝ := x0 coord
  let F : Set (Fin k → ℝ) := {x ∈ P | x coord = Mval}
  have hF_ne : F.Nonempty := ⟨x0, hx0P, rfl⟩
  let Arow : ι → (Fin k → ℝ) := fun i j => (A i j : ℝ)
  let tight (x : Fin k → ℝ) : Finset ι :=
    Finset.univ.filter fun i => ∑ j, (A i j : ℝ) * x j = (b i : ℝ)
  let rk (x : Fin k → ℝ) : ℕ :=
    Module.finrank ℝ (Submodule.span ℝ (Arow '' (tight x : Set ι)))
  have hrk_le : ∀ x, rk x ≤ k := fun x => by
    have := Submodule.finrank_le (Submodule.span ℝ (Arow '' (tight x : Set ι)))
    simpa [Module.finrank_fin_fun] using this
  let rkSet : Finset ℕ := (Finset.range (k + 1)).filter fun r => ∃ x ∈ F, rk x = r
  have hrkSet_ne : rkSet.Nonempty :=
    ⟨rk x0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x0)), x0, ⟨hx0P, rfl⟩, rfl⟩⟩
  obtain ⟨xstar, hxstarF, hxstar_rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem rkSet hrkSet_ne)).2
  have hxstar_maxrk : ∀ x ∈ F, rk x ≤ rk xstar := by
    intro x hxF
    rw [hxstar_rk]
    exact Finset.le_max' rkSet (rk x)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x)), x, hxF, rfl⟩)
  have hrk_full : rk xstar = k := by
    by_contra hne
    have hlt : rk xstar < k := lt_of_le_of_ne (hrk_le xstar) hne
    let S := Submodule.span ℝ (Arow '' (tight xstar : Set ι))
    let L' : (Fin k → ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
      { toFun := fun d =>
          { toFun := fun v => ∑ j, v.1 j * d j
            map_add' := fun v1 v2 => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        map_add' := fun d1 d2 => by ext v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c d => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L') := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L'
      have h2 : Module.finrank ℝ (LinearMap.range L') ≤ Module.finrank ℝ (S →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (S →ₗ[ℝ] ℝ) = Module.finrank ℝ S := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have h4 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      have hltS : Module.finrank ℝ S < k := hlt
      omega
    have hker_ne : LinearMap.ker L' ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hd_orth : ∀ v ∈ S, ∑ j, v j * d j = 0 := fun v hv => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hd_ker) ⟨v, hv⟩
      simpa [L'] using this
    have hd_tight : ∀ i ∈ tight xstar, ∑ j, (A i j : ℝ) * d j = 0 := fun i hi =>
      hd_orth (Arow i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hd_coord : d coord = 0 := by
      by_contra hne0
      let Slack := (Finset.univ \ tight xstar).filter fun i => ∑ j, (A i j : ℝ) * d j ≠ 0
      let t0 : ℝ := if hSl : Slack.Nonempty then
          (Slack.image fun i => ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j|).min'
            (hSl.image _)
        else 1
      have ht0_pos : 0 < t0 := by
        by_cases hSl : Slack.Nonempty
        · have hmem : t0 ∈ Slack.image fun i =>
              ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
            simp only [t0, dif_pos hSl]; exact Finset.min'_mem _ _
          obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
          have hnt : i ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          have hne_ad : ∑ j, (A i j : ℝ) * d j ≠ 0 := (Finset.mem_filter.mp hi).2
          have hlt_i : ∑ j, (A i j : ℝ) * xstar j < (b i : ℝ) :=
            lt_of_le_of_ne (hxstarF.1 i) fun h => hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [← hi_eq]
          exact div_pos (by linarith) (abs_pos.mpr hne_ad)
        · simp only [t0, dif_neg hSl]; exact zero_lt_one
      let sgn : ℝ := if 0 < d coord then -1 else 1
      let xnew : Fin k → ℝ := fun j => xstar j + (sgn * t0) * d j
      have hxnewP : xnew ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xnew j =
            (∑ j, (A i j : ℝ) * xstar j) + (sgn * t0) * ∑ j, (A i j : ℝ) * d j := by
          simp only [xnew, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
        · by_cases had : ∑ j, (A i j : ℝ) * d j = 0
          · rw [had, mul_zero, add_zero]; exact hxstarF.1 i
          · have hiSl : i ∈ Slack :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, had⟩
            have hle_t0 : t0 ≤ ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
              have hSl : Slack.Nonempty := ⟨i, hiSl⟩
              simp only [t0, dif_pos hSl]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiSl)
            have h1 : t0 * |∑ j, (A i j : ℝ) * d j| ≤ (b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j :=
              (le_div_iff₀ (abs_pos.mpr had)).mp hle_t0
            have h2 : (sgn * t0) * ∑ j, (A i j : ℝ) * d j ≤ t0 * |∑ j, (A i j : ℝ) * d j| := by
              have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
              calc (sgn * t0) * ∑ j, (A i j : ℝ) * d j
                  ≤ |(sgn * t0) * ∑ j, (A i j : ℝ) * d j| := le_abs_self _
                _ = |sgn| * |t0| * |∑ j, (A i j : ℝ) * d j| := by simp [abs_mul]
                _ = t0 * |∑ j, (A i j : ℝ) * d j| := by rw [hsgn, abs_of_pos ht0_pos, one_mul]
            linarith
      have hlt_M : xnew coord < Mval := by
        have hneg_prod : sgn * d coord < 0 := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : d coord < 0 := lt_of_le_of_ne (not_lt.mp h) hne0; linarith
        dsimp only [xnew]; rw [hxstarF.2]
        have : (sgn * t0) * d coord < 0 := by
          have : (sgn * t0) * d coord = t0 * (sgn * d coord) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg ht0_pos hneg_prod
        linarith
      have hge_M : Mval ≤ xnew coord := hx0min hxnewP
      linarith
    let PosRows := (Finset.univ \ tight xstar).filter fun i => 0 < ∑ j, (A i j : ℝ) * d j
    have hPos_ne : PosRows.Nonempty := by
      by_contra hempty
      have hle0 : ∀ i, ∑ j, (A i j : ℝ) * d j ≤ 0 := by
        intro i
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit]
        · by_contra hgt; push Not at hgt
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hgt⟩⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, d j0 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (funext h)
      let T : ℝ := (R + |xstar j0| + 1) / |d j0|
      have hT_nn : 0 ≤ T := by
        have hR0 : 0 ≤ R := le_trans (abs_nonneg (xstar j0)) (hP_bdd xstar hxstarF.1 j0)
        exact div_nonneg (by linarith [abs_nonneg (xstar j0)]) (abs_nonneg (d j0))
      let xT : Fin k → ℝ := fun j => xstar j + T * d j
      have hxTP : xT ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xT j =
            (∑ j, (A i j : ℝ) * xstar j) + T * ∑ j, (A i j : ℝ) * d j := by
          simp only [xT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        have : T * ∑ j, (A i j : ℝ) * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_nn (hle0 i)
        linarith [hxstarF.1 i]
      have hbddT := hP_bdd xT hxTP j0
      have hcalcT : T * |d j0| = R + |xstar j0| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj0)
      have htri : T * |d j0| ≤ |xT j0| + |xstar j0| := by
        have : T * d j0 = xT j0 - xstar j0 := by simp [xT]
        calc T * |d j0| = |T * d j0| := by rw [abs_mul, abs_of_nonneg hT_nn]
          _ = |xT j0 - xstar j0| := by rw [this]
          _ ≤ |xT j0| + |xstar j0| := abs_sub _ _
      linarith
    let stepLen : ι → ℝ := fun i =>
      ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / (∑ j, (A i j : ℝ) * d j)
    obtain ⟨ihit, hihit_mem, hihit_min⟩ := PosRows.exists_min_image stepLen hPos_ne
    have hihit_nt : ihit ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hihit_mem).1).2
    have hihit_pos : 0 < ∑ j, (A ihit j : ℝ) * d j := (Finset.mem_filter.mp hihit_mem).2
    let tstar : ℝ := stepLen ihit
    have htstar_pos : 0 < tstar := by
      have hlt_i : ∑ j, (A ihit j : ℝ) * xstar j < (b ihit : ℝ) :=
        lt_of_le_of_ne (hxstarF.1 ihit) fun h => hihit_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, h⟩)
      exact div_pos (by linarith) hihit_pos
    let x' : Fin k → ℝ := fun j => xstar j + tstar * d j
    have hx'P : x' ∈ P := by
      intro i
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      by_cases hit : i ∈ tight xstar
      · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
      · by_cases hpos : 0 < ∑ j, (A i j : ℝ) * d j
        · have hiPos : i ∈ PosRows :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hpos⟩
          have hle := hihit_min i hiPos
          have := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : ∑ j, (A i j : ℝ) * d j ≤ 0 := not_lt.mp hpos
          have : tstar * ∑ j, (A i j : ℝ) * d j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hle0
          linarith [hxstarF.1 i]
    have hx'F : x' ∈ F := ⟨hx'P, by simp [x', hd_coord, hxstarF.2]⟩
    have htight_sub : tight xstar ⊆ tight x' := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc, hd_tight i hi, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hi).2
    have hihit_tight' : ihit ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, ?_⟩
      have hcalc : ∑ j, (A ihit j : ℝ) * x' j =
          (∑ j, (A ihit j : ℝ) * xstar j) + tstar * ∑ j, (A ihit j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      have hmul : tstar * ∑ j, (A ihit j : ℝ) * d j = (b ihit : ℝ) - ∑ j, (A ihit j : ℝ) * xstar j :=
        div_mul_cancel₀ _ (ne_of_gt hihit_pos)
      linarith
    have hS_lt : S < Submodule.span ℝ (Arow '' (tight x' : Set ι)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))) ?_
      intro heq
      have hmemS : Arow ihit ∈ S := heq ▸ Submodule.subset_span ⟨ihit, hihit_tight', rfl⟩
      linarith [hd_orth (Arow ihit) hmemS]
    have hrk_lt : rk xstar < rk x' := Submodule.finrank_lt_finrank_of_lt hS_lt
    linarith [hxstar_maxrk x' hx'F]
  have hspan_top : Submodule.span ℝ (Arow '' (tight xstar : Set ι)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk_full)
  obtain ⟨s_sub, hs_sub, hs_basis⟩ :=
    exists_linearIndependent ℝ (Arow '' (tight xstar : Set ι))
  have hs_span : Submodule.span ℝ s_sub = ⊤ := by rw [hs_basis.1, hspan_top]
  have hs_fin : s_sub.Finite := ((tight xstar).finite_toSet.image Arow).subset hs_sub
  let _ : Fintype s_sub := hs_fin.fintype
  let bas : Module.Basis s_sub ℝ (Fin k → ℝ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_card : Fintype.card s_sub = k := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eBasis : Fin k ≃ s_sub := (Fintype.equivFinOfCardEq hs_card).symm
  have hchoose : ∀ r : Fin k, ∃ i ∈ tight xstar, Arow i = (eBasis r).1 := fun r => by
    obtain ⟨i, hi, heq⟩ := hs_sub (eBasis r).2; exact ⟨i, hi, heq⟩
  choose σ hσ_tight hσ_eq using hchoose
  let Mℤ : Matrix (Fin k) (Fin k) ℤ := fun r j => A (σ r) j
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := fun r j => (A (σ r) j : ℝ)
  let rhsℤ : Fin k → ℤ := fun r => b (σ r)
  let rhsℝ : Fin k → ℝ := fun r => (b (σ r) : ℝ)
  have hMℝ_eq : Mℝ = Mℤ.map (Int.castRingHom ℝ) := by ext r j; rfl
  have hMℝ_li : LinearIndependent ℝ (fun r : Fin k => Mℝ r) := by
    have hfun : (fun r : Fin k => Mℝ r) = (fun v : s_sub => v.1) ∘ eBasis := by
      ext r j; exact congrFun (hσ_eq r) j
    rw [hfun]; exact hs_basis.2.comp eBasis eBasis.injective
  have hMℝ_det : Mℝ.det ≠ 0 := by
    intro hdet0
    have hnot : ¬ LinearIndependent ℝ Mℝ.row := by
      rw [Matrix.linearIndependent_rows_iff_isUnit]
      intro hu
      obtain ⟨Bmat, hBmat⟩ := hu.exists_left_inv
      have h1 := congrArg Matrix.det hBmat
      rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
      exact one_ne_zero h1.symm
    exact hnot hMℝ_li
  have hMℤ_det : Mℤ.det ≠ 0 := by
    intro h0
    have hmap : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    rw [h0, Int.cast_zero] at hmap; exact hMℝ_det hmap.symm
  have hmul_xstar : Mℝ.mulVec xstar = rhsℝ := by
    ext r; simp only [Matrix.mulVec, dotProduct, Mℝ, rhsℝ]
    exact (Finset.mem_filter.mp (hσ_tight r)).2
  have hcramer_eq : Mℝ.det • xstar = Mℝ.cramer rhsℝ := by
    have h1 : Mℝ.mulVec (Mℝ.cramer rhsℝ) = Mℝ.det • rhsℝ := Matrix.mulVec_cramer Mℝ rhsℝ
    have h2 : Mℝ.mulVec (Mℝ.det • xstar) = Mℝ.det • rhsℝ := by rw [Matrix.mulVec_smul, hmul_xstar]
    have h3 : Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) = 0 := by
      rw [Matrix.mulVec_sub, h2, h1, sub_self]
    have hinv : Mℝ⁻¹ * Mℝ = 1 := Matrix.nonsing_inv_mul Mℝ (isUnit_iff_ne_zero.mpr hMℝ_det)
    have h4 : Mℝ.det • xstar - Mℝ.cramer rhsℝ = 0 := by
      calc Mℝ.det • xstar - Mℝ.cramer rhsℝ
          = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by simp
        _ = (Mℝ⁻¹ * Mℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by rw [hinv]
        _ = Mℝ⁻¹.mulVec (Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h3, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h4
  let xQ : Fin k → ℚ := fun j => Rat.divInt (Mℤ.cramer rhsℤ j) Mℤ.det
  have hxQ_val : ∀ j : Fin k, (xQ j : ℝ) = xstar j := by
    intro j
    have hcram_cast : ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) = Mℝ.cramer rhsℝ j := by
      simp only [Matrix.cramer_apply]
      have hupd : Mℝ.updateCol j rhsℝ = (Mℤ.updateCol j rhsℤ).map (Int.castRingHom ℝ) := by
        ext r col
        simp only [Matrix.map_apply, Matrix.updateCol_apply, Int.coe_castRingHom]
        by_cases hj : col = j <;> simp [hj, rhsℝ, rhsℤ, Mℝ, Mℤ]
      rw [hupd]; exact (Int.castRingHom ℝ).map_det (Mℤ.updateCol j rhsℤ)
    have hdet_cast : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    have hcoord : Mℝ.det * xstar j = Mℝ.cramer rhsℝ j := by simpa using congrFun hcramer_eq j
    have hdiv : (xQ j : ℝ) = ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) / ((Mℤ.det : ℤ) : ℝ) := by
      simp only [xQ, Rat.divInt_eq_div]; push_cast; rfl
    rw [hdiv, hcram_cast, hdet_cast, ← hcoord, mul_div_cancel_left₀ _ hMℝ_det]
  refine ⟨xQ, σ, ?_, ?_, ?_, hMℤ_det, fun _ => rfl⟩
  · intro i
    have hreal : ∑ j, (A i j : ℝ) * (xQ j : ℝ) ≤ (b i : ℝ) := by
      simp_rw [hxQ_val]
      exact hxstarF.1 i
    exact_mod_cast hreal
  · intro x hx
    rw [hxQ_val coord, hxstarF.2]
    exact hx0min hx
  · intro r
    have hreal : ∑ j, (A (σ r) j : ℝ) * (xQ j : ℝ) = (b (σ r) : ℝ) := by
      simp_rw [hxQ_val]
      exact (Finset.mem_filter.mp (hσ_tight r)).2
    exact_mod_cast hreal

private lemma encodePosNum_lt_two_pow : ∀ n : PosNum, (n : ℕ) < 2 ^ (Computability.encodePosNum n).length
  | PosNum.one => by simp [Computability.encodePosNum]
  | PosNum.bit0 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]; omega
  | PosNum.bit1 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit1]; omega

private lemma nat_lt_two_pow_bitEncode (n : ℕ) :
    n < 2 ^ (BitstringEncoding.bitEncode n).length := by
  change n < 2 ^ (Computability.encodeNat n).length
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  rw [← hcast]
  cases h : (n : Num) with
  | zero => simp [Computability.encodeNum]
  | pos m => simpa [Computability.encodeNum] using encodePosNum_lt_two_pow m

private lemma bitEncode_prod_length {α β : Type*} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (BitstringEncoding.bitEncode p).length =
    2 * (BitstringEncoding.bitEncode p.1).length + 1 + (BitstringEncoding.bitEncode p.2).length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
    BitstringEncoding.bitEncode p.2).length = _
  rw [List.length_append, BitstringEncoding.length_delimit]

private lemma bitEncode_list_length_ge_len {α : Type*} [BitstringEncoding α] (l : List α) :
    l.length ≤ (BitstringEncoding.bitEncode l).length := by
  change l.length ≤ (((l.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length
  simpa using BitstringEncoding.length_le_length_flatten_delimit (l.map BitstringEncoding.bitEncode)

private lemma bitEncode_list_sum_le {α : Type*} [BitstringEncoding α] (l : List α) :
    (l.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (BitstringEncoding.bitEncode a).length +
        (t.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
        BitstringEncoding.bitEncode t).length
    rw [List.length_append, BitstringEncoding.length_delimit]; omega

private lemma bitEncode_list_get_le {α : Type*} [BitstringEncoding α] (l : List α) (i : Fin l.length) :
    (BitstringEncoding.bitEncode (l.get i)).length ≤ (BitstringEncoding.bitEncode l).length := by
  have hmem : (BitstringEncoding.bitEncode (l.get i)).length ∈
      l.map (fun x => (BitstringEncoding.bitEncode x).length) :=
    List.mem_map_of_mem (List.get_mem l i)
  exact le_trans (List.le_sum_of_mem hmem) (bitEncode_list_sum_le l)

private lemma rat_num_lt_two_pow_bitEncode (q : ℚ) :
    q.num.natAbs < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  have h2 := bitEncode_prod_length (q.num.toNat, (-q.num).toNat)
  dsimp only at h1 h2
  have h3 := nat_lt_two_pow_bitEncode q.num.toNat
  have h4 := nat_lt_two_pow_bitEncode (-q.num).toNat
  change (BitstringEncoding.bitEncode q).length = _ at h1
  change (BitstringEncoding.bitEncode q.num).length = _ at h2
  have hlen1 : (BitstringEncoding.bitEncode q.num.toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  have hlen2 : (BitstringEncoding.bitEncode (-q.num).toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  rcases le_or_gt 0 q.num with hnn | hneg
  · have heq : q.num.natAbs = q.num.toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) hlen1)
  · have heq : q.num.natAbs = (-q.num).toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) hlen2)

private lemma rat_den_lt_two_pow_bitEncode (q : ℚ) :
    q.den < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  dsimp only at h1
  change (BitstringEncoding.bitEncode q).length = _ at h1
  exact lt_of_lt_of_le (nat_lt_two_pow_bitEncode q.den)
    (Nat.pow_le_pow_right (by norm_num) (by omega))


private lemma abs_rat_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  calc
    |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ (q.den : ℚ) by positivity)]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)
    _ = _ := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private abbrev BoxRow (ι : Type) (n : ℕ) := ι ⊕ ((Bool × Fin n) ⊕ Bool)

private def boxA {ι : Type} {n : ℕ} (A : Matrix ι (Fin n) ℤ) :
    Matrix (BoxRow ι n) (Fin (n + 1)) ℤ
  | .inl i, j => Fin.cases 0 (A i) j
  | .inr (.inl (s, i)), j =>
      Fin.cases (-1) (fun k => if i = k then if s then 1 else -1 else 0) j
  | .inr (.inr s), j => Fin.cases (if s then 1 else -1) (fun _ => 0) j

private def boxB {ι : Type} {n : ℕ} (b : ι → ℤ) (cap : ℤ) : BoxRow ι n → ℤ
  | .inl i => b i
  | .inr (.inl _) => 0
  | .inr (.inr s) => if s then cap else 0

private lemma boxA_eval {ι K : Type} [Ring K] {n : ℕ}
    (A : Matrix ι (Fin n) ℤ) (y : Fin (n + 1) → K) (i : BoxRow ι n) :
    (∑ j, (boxA A i j : K) * y j) =
      match i with
      | .inl q => ∑ j, (A q j : K) * y j.succ
      | .inr (.inl (s, k)) => -y 0 + (if s then y k.succ else -y k.succ)
      | .inr (.inr s) => if s then y 0 else -y 0 := by
  cases i with
  | inl i => simp [Fin.sum_univ_succ, boxA]
  | inr i =>
    rcases i with ⟨s, k⟩ | s
    · cases s <;> simp [Fin.sum_univ_succ, boxA]
    · cases s <;> simp [Fin.sum_univ_succ, boxA]

private lemma exists_bounded_feasible {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (h : ∃ x : Fin n → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ)) :
    ∃ x : Fin n → ℚ, (∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ)) ∧
      ∀ j, |x j| ≤ ((n + 1).factorial * B ^ (n + 1) : ℕ) := by
  obtain ⟨x, hx⟩ := h
  let c : ℕ := ∑ j : Fin n, (x j).num.natAbs
  let cap : ℤ := (c : ℤ) + 1
  let xR : Fin (n + 1) → ℝ := Fin.cons (c : ℝ) fun j => (x j : ℝ)
  have hc : ∀ j : Fin n, |x j| ≤ (c : ℚ) := by
    intro j
    refine (abs_rat_le_num _).trans ?_
    exact_mod_cast
      (Finset.single_le_sum (f := fun j : Fin n => (x j).num.natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j))
  have hcR : ∀ j : Fin n, |(x j : ℝ)| ≤ (c : ℝ) := by
    intro j
    exact_mod_cast hc j
  have hxR : ∀ i : BoxRow ι n, ∑ j, (boxA A i j : ℝ) * xR j ≤ (boxB b cap i : ℝ) := by
    intro i
    rw [boxA_eval]
    rcases i with i | (⟨s, j⟩ | s)
    · simpa [xR, boxB] using (show (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (b i : ℝ) by
        exact_mod_cast hx i)
    · cases s
      · have hj : -(x j : ℝ) ≤ (c : ℝ) := by linarith [(abs_le.mp (hcR j)).1]
        simpa [xR, boxB, neg_add_eq_sub, sub_nonpos] using hj
      · simpa [xR, boxB, neg_add_eq_sub, sub_nonpos] using (abs_le.mp (hcR j)).2
    · cases s <;> simp [xR, boxB, cap]
  have hbox (y : Fin (n + 1) → ℝ)
      (hy : ∀ i, ∑ j, (boxA A i j : ℝ) * y j ≤ (boxB b cap i : ℝ)) :
      ∀ j, |y j| ≤ (cap : ℝ) := by
    have hu := hy (.inr (.inr true))
    have hl := hy (.inr (.inr false))
    simp [boxA_eval, boxB] at hu hl
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [abs_of_nonneg (by linarith : 0 ≤ y 0)]
      exact hu
    · have hp := hy (.inr (.inl (true, k)))
      have hn := hy (.inr (.inl (false, k)))
      simp [boxA_eval, boxB] at hp hn
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨y, σ, hy, hmin, htight, hdet, hcramer⟩ :=
    polytope_min_basis (boxA A) (boxB b cap) 0 (cap : ℝ) ⟨xR, hxR⟩ hbox
  have hy0 : y 0 ≤ (c : ℚ) := by
    have h := hmin xR hxR
    change (y 0 : ℝ) ≤ (c : ℝ) at h
    exact_mod_cast h
  have hnocap (r : Fin (n + 1)) : σ r ≠ .inr (.inr true) := by
    intro heq
    have hh := htight r
    rw [heq, boxA_eval] at hh
    simp [boxB, cap] at hh
    linarith
  let M := (boxA A).submatrix σ id
  have hM : ∀ i j, (M i j).natAbs ≤ B := by
    intro i j
    change (boxA A (σ i) j).natAbs ≤ B
    refine Fin.cases ?_ (fun k => ?_) j <;> rcases σ i with q | (⟨s, r⟩ | s)
    · simp [boxA]
    · simpa [boxA] using hB
    · cases s <;> simpa [boxA] using hB
    · simpa [boxA] using hA q k
    · by_cases hr : r = k
      · cases s <;> simpa [boxA, hr] using hB
      · simp [boxA, hr]
    · simp [boxA]
  have hRhs : ∀ i, ((boxB b cap ∘ σ) i).natAbs ≤ B := by
    intro i
    have hu := hnocap i
    rcases heq : σ i with q | (⟨s, r⟩ | s)
    · simpa [heq, boxB] using hb q
    · simp [heq, boxB]
    · cases s
      · simp [heq, boxB]
      · exact (hu heq).elim
  refine ⟨fun j => y j.succ, ?_, ?_⟩
  · intro i
    simpa [boxA_eval, boxB] using hy (.inl i)
  · intro j
    change |y j.succ| ≤ _
    rw [hcramer j.succ, Rat.divInt_eq_div, abs_div]
    have hnumer := det_bound (M.updateCol j.succ (boxB b cap ∘ σ)) B (fun i k => by
      by_cases h : k = j.succ
      · simpa [Matrix.updateCol_apply, h] using hRhs i
      · simpa [Matrix.updateCol_apply, h] using hM i k)
    rw [Matrix.cramer_apply]
    have hden : (1 : ℚ) ≤ |(M.det : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast Int.natAbs_pos.mpr hdet
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hnumer

private lemma size_bounds (z : Input) :
    2 ≤ size z ∧ z.1.length + 1 ≤ size z ∧ z.2.length ≤ size z := by
  have hp := bitEncode_prod_length z
  have hd := bitEncode_list_length_ge_len z.1
  have hr := bitEncode_list_length_ge_len z.2
  unfold size
  omega

private lemma encoded_row_bound (z : Input) (i : Fin z.2.length) :
    (bitEncode (z.2.get i)).length ≤ size z := by
  have h := bitEncode_list_get_le z.2 i
  have hp := bitEncode_prod_length z
  unfold size
  omega

private def coefficients (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) : ℚ :=
  Fin.cases (z.2.get i).2 (fun k => (z.2.get i).1[k.val]?.getD 0) j

private lemma coeff_bounds (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) :
    (coefficients z i j).num.natAbs ≤ 2 ^ size z ∧
    (coefficients z i j).den ≤ 2 ^ size z := by
  have hrow := encoded_row_bound z i
  have hp := bitEncode_prod_length (z.2.get i)
  have of_length (q : ℚ) (hq : (bitEncode q).length ≤ size z) :
      q.num.natAbs ≤ 2 ^ size z ∧ q.den ≤ 2 ^ size z :=
    ⟨(rat_num_lt_two_pow_bitEncode q).le.trans (Nat.pow_le_pow_right (by decide) hq),
      (rat_den_lt_two_pow_bitEncode q).le.trans (Nat.pow_le_pow_right (by decide) hq)⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · have h : (bitEncode (z.2.get i).2).length ≤ size z := by omega
    exact of_length _ h
  · change ((z.2.get i).1[k.val]?.getD 0).num.natAbs ≤ 2 ^ size z ∧
      ((z.2.get i).1[k.val]?.getD 0).den ≤ 2 ^ size z
    by_cases hk : k.val < (z.2.get i).1.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some]
      have h := bitEncode_list_get_le (z.2.get i).1 ⟨k.val, hk⟩
      exact of_length _ (h.trans (by omega))
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk), Option.getD_none]
      exact ⟨by simp, by exact Nat.one_le_two_pow⟩

private def commonDen (z : Input) : ℕ :=
  ∏ p : Fin z.2.length × Fin (z.1.length + 1), (coefficients z p.1 p.2).den

private lemma commonDen_pos (z : Input) : 0 < commonDen z :=
  Finset.prod_pos fun p _ => (coefficients z p.1 p.2).den_pos

private lemma commonDen_dvd (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) :
    (coefficients z i j).den ∣ commonDen z :=
  Finset.dvd_prod_of_mem (fun p : Fin z.2.length × Fin (z.1.length + 1) =>
    (coefficients z p.1 p.2).den) (Finset.mem_univ (i, j))

private lemma commonDen_bound (z : Input) : commonDen z ≤ 2 ^ (size z ^ 3) := by
  have hk : z.2.length * (z.1.length + 1) ≤ size z ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (size_bounds z).2.2 (size_bounds z).2.1
  calc
    commonDen z ≤ ∏ _p : Fin z.2.length × Fin (z.1.length + 1), 2 ^ size z :=
      Finset.prod_le_prod (fun p _ => Nat.zero_le _) (fun p _ => (coeff_bounds z p.1 p.2).2)
    _ = 2 ^ (size z * (z.2.length * (z.1.length + 1))) := by simp [pow_mul]
    _ ≤ 2 ^ (size z ^ 3) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ size z * size z ^ 2 := Nat.mul_le_mul_left _ hk
        _ = _ := by ring

private def integralEntry (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) : ℤ :=
  (↑(commonDen z / (coefficients z i j).den) : ℤ) * (coefficients z i j).num

private lemma integralEntry_cast (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) :
    (integralEntry z i j : ℚ) = (commonDen z : ℚ) * coefficients z i j := by
  let q := coefficients z i j
  have h := Nat.div_mul_cancel (commonDen_dvd z i j)
  change commonDen z / q.den * q.den = commonDen z at h
  have hQ : ((commonDen z / q.den : ℕ) : ℚ) * (q.den : ℚ) = (commonDen z : ℚ) := by
    exact_mod_cast h
  have hden : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  simp only [integralEntry, Int.cast_mul, Int.cast_natCast]
  change ((commonDen z / q.den : ℕ) : ℚ) * (q.num : ℚ) = (commonDen z : ℚ) * q
  rw [← hQ, mul_assoc]
  congr 1
  have hnum := (div_eq_iff (ne_of_gt hden)).mp (Rat.num_div_den q)
  rw [hnum, mul_comm]

private def integralBound (z : Input) : ℕ := 2 ^ (size z ^ 3 + size z)

private lemma integralEntry_bound (z : Input) (i : Fin z.2.length) (j : Fin (z.1.length + 1)) :
    (integralEntry z i j).natAbs ≤ integralBound z := by
  unfold integralEntry integralBound
  rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (commonDen_bound z))
    (coeff_bounds z i j).1

private lemma factorial_bound (z : Input) :
    (z.1.length + 1).factorial * integralBound z ^ (z.1.length + 1) ≤ magnitude z := by
  let N := size z
  let k := z.1.length + 1
  have hN : 2 ≤ N := (size_bounds z).1
  have hk : k ≤ N := (size_bounds z).2.1
  have hsmall : N ≤ N ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < N) (show 1 ≤ 3 by decide)
  have hthree : 3 ≤ N ^ 2 := by nlinarith
  have hexp : (N ^ 3 + 2 * N) * k ≤ N ^ 6 := by
    calc
      _ ≤ (3 * N ^ 3) * N := Nat.mul_le_mul (by omega) hk
      _ ≤ (N ^ 2 * N ^ 3) * N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hthree)
      _ = _ := by ring
  change k.factorial * (2 ^ (N ^ 3 + N)) ^ k ≤ 2 ^ (N ^ 6)
  calc
    _ ≤ (2 ^ N) ^ k * (2 ^ (N ^ 3 + N)) ^ k :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow k).trans
        (Nat.pow_le_pow_left (hk.trans (Nat.lt_two_pow_self (n := N)).le) _))
    _ = 2 ^ ((N ^ 3 + 2 * N) * k) := by rw [← mul_pow, ← pow_add, ← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

private def coeffMatrix (z : Input) : Matrix (Fin z.2.length) (Fin z.1.length) ℤ :=
  fun i j => integralEntry z i j.succ

private def coeffRhs (z : Input) : Fin z.2.length → ℤ :=
  fun i => integralEntry z i 0

private lemma integral_system_iff (z : Input) (x : Fin z.1.length → ℚ) (i : Fin z.2.length) :
    (∑ j, (coeffMatrix z i j : ℚ) * x j) ≤ (coeffRhs z i : ℚ) ↔
      (∑ j, (z.2.get i).1[j.val]?.getD 0 * x j) ≤ (z.2.get i).2 := by
  have hD : 0 < (commonDen z : ℚ) := by exact_mod_cast commonDen_pos z
  simp only [coeffRhs, coeffMatrix, integralEntry_cast, coefficients, Fin.cases_zero,
    Fin.cases_succ, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ hD

private lemma normalize_get (n : ℕ) (a : List ℚ) (j : Fin n) :
    (normalize n a)[j.val]?.getD 0 = a[j.val]?.getD 0 := by
  simp [normalize, j.isLt]

private lemma normalized_dot (n : ℕ) (a x : List ℚ) :
    rowDot n (normalize n a) x = rowDot n a x := by
  simp only [rowDot, normalize_get]

private lemma row_abs_bound (z : Input) (i : Fin z.2.length) :
    (∑ j : Fin z.1.length, |(z.2.get i).1[j.val]?.getD (0 : ℚ)|) ≤ (magnitude z : ℚ) := by
  let N := size z
  have hl : z.1.length ≤ N := by have := (size_bounds z).2.1; omega
  have hN : 2 ≤ N := (size_bounds z).1
  have hpow : 2 * N ≤ N ^ 6 := by
    have h1 : N ^ 2 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (by nlinarith : 2 * N ≤ N ^ 2).trans h1
  calc
    _ ≤ ∑ _j : Fin z.1.length, ((2 ^ N : ℕ) : ℚ) := by
      refine Finset.sum_le_sum fun j _ => (abs_rat_le_num _).trans ?_
      exact_mod_cast (coeff_bounds z i j.succ).1
    _ = ((z.1.length * 2 ^ N : ℕ) : ℚ) := by simp [Nat.cast_mul]
    _ ≤ (magnitude z : ℚ) := by
      norm_cast
      change z.1.length * 2 ^ N ≤ 2 ^ (N ^ 6)
      calc
        _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul_right _ (hl.trans (Nat.lt_two_pow_self (n := N)).le)
        _ = 2 ^ (2 * N) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hpow

private lemma list_ofFn_getD {n : ℕ} (f : Fin n → ℚ) (j : Fin n) :
    (List.ofFn f)[j.val]?.getD 0 = f j := by
  simp [j.isLt]

private lemma precision_pos (z : Input) : 0 < precision z := by
  unfold precision precisionDen
  positivity

private lemma magnitude_pos (z : Input) : 0 < (magnitude z : ℚ) := by
  unfold magnitude
  positivity

private lemma width_le_one (z : Input) : boxWidth z ≤ 1 := by
  have hmag : (1 : ℚ) ≤ (magnitude z : ℚ) := by exact_mod_cast magnitude_pos z
  have hPrecNat : 0 < precisionDen z := pow_pos (by decide) _
  have hprec : (1 : ℚ) ≤ (precisionDen z : ℚ) :=
    Nat.one_le_cast.mpr hPrecNat
  have h : precision z ≤ 1 := by
    unfold precision
    exact (div_le_iff₀ (Nat.cast_pos.mpr hPrecNat)).mpr (by simpa only [one_mul] using hprec)
  exact (div_le_self (precision_pos z).le hmag).trans h

private theorem perturb_complete (d : List Bool) (cons : List Row)
    (h : ∃ x : List ℚ, x.length = d.length ∧ ∀ r ∈ cons, rowDot d.length r.1 x ≤ r.2) :
    ∃ x : List ℚ, x.length = d.length ∧
      (∀ j : Fin d.length, |x[j.val]?.getD 0| + boxWidth (d, cons) ≤ radius (d, cons)) ∧
      ∀ y : List ℚ, y.length = d.length →
        (∀ j : Fin d.length, |y[j.val]?.getD 0 - x[j.val]?.getD 0| ≤ boxWidth (d, cons)) →
        ∀ r ∈ (perturb (d, cons)).1.2, rowDot d.length r.1 y ≤ r.2 := by
  let z : Input := (d, cons)
  obtain ⟨x, _, hx⟩ := h
  have hfeas : ∃ f : Fin z.1.length → ℚ,
      ∀ i, ∑ j, (coeffMatrix z i j : ℚ) * f j ≤ (coeffRhs z i : ℚ) := by
    refine ⟨fun j => x[j.val]?.getD 0, fun i => (integral_system_iff z _ i).mpr ?_⟩
    exact hx _ (List.get_mem z.2 i)
  obtain ⟨f, hf, hfbd⟩ := exists_bounded_feasible (coeffMatrix z) (coeffRhs z)
    (integralBound z) Nat.one_le_two_pow
    (fun i j => integralEntry_bound z i j.succ) (fun i => integralEntry_bound z i 0) hfeas
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
  · intro j
    rw [list_ofFn_getD]
    have hmag : |f j| ≤ (magnitude z : ℚ) :=
      (hfbd j).trans (by exact_mod_cast factorial_bound z)
    exact add_le_add hmag (width_le_one z)
  · intro y _ hdist r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    change rowDot d.length (normalize d.length a.1) y ≤ a.2 + precision z
    rw [normalized_dot]
    have hfx := (integral_system_iff z f i).mp (hf i)
    change (∑ j : Fin d.length, (cons.get i).1[j.val]?.getD 0 * f j) ≤ (cons.get i).2 at hfx
    change cons.get i = a at hi
    rw [hi] at hfx
    have hsum := row_abs_bound z i
    change (∑ j : Fin d.length, |(cons.get i).1[j.val]?.getD (0 : ℚ)|) ≤ (magnitude z : ℚ) at hsum
    rw [hi] at hsum
    have hw : 0 ≤ boxWidth z := div_nonneg (precision_pos z).le (magnitude_pos z).le
    have hterm (j : Fin d.length) :
        a.1[j.val]?.getD 0 * (y[j.val]?.getD 0 - f j) ≤
          |a.1[j.val]?.getD 0| * boxWidth z := by
      have hdj := hdist j
      rw [list_ofFn_getD] at hdj
      calc
        _ ≤ |a.1[j.val]?.getD 0 * (y[j.val]?.getD 0 - f j)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hdj (abs_nonneg _)
    have hchange :
        (∑ j : Fin d.length, a.1[j.val]?.getD 0 * (y[j.val]?.getD 0 - f j)) ≤ precision z := by
      calc
        _ ≤ ∑ j : Fin d.length, |a.1[j.val]?.getD 0| * boxWidth z :=
          Finset.sum_le_sum fun j _ => hterm j
        _ ≤ (magnitude z : ℚ) * boxWidth z := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum hw
        _ = precision z := by
          unfold boxWidth
          exact mul_div_cancel₀ _ (magnitude_pos z).ne'
    simp only [mul_sub, Finset.sum_sub_distrib] at hchange
    unfold rowDot
    linarith

open Matrix

private lemma abs_dot_le {ι : Type} [Fintype ι] (u v : ι → ℚ) (a b : ℚ)
    (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) (_hb : 0 ≤ b) :
    |u ⬝ᵥ v| ≤ (Fintype.card ι : ℚ) * a * b := by
  calc
    _ ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, a * b := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hv i) ((abs_nonneg _).trans (hu i)))
    _ = _ := by simp [mul_assoc]

private lemma row_span_orthogonal {ι : Type} {n : ℕ} (a : ι → (Fin n → ℚ)) (S : Finset ι)
    {v : Fin n → ℚ} (hv : ∀ i ∈ S, a i ⬝ᵥ v = 0)
    {w : Fin n → ℚ} (hw : w ∈ Submodule.span ℚ (a '' (↑S : Set ι))) :
    w ⬝ᵥ v = 0 := by
  let L : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => u ⬝ᵥ v
      map_add' := fun u₁ u₂ => by rw [dotProduct_comm, dotProduct_add, dotProduct_comm v u₁,
        dotProduct_comm v u₂]
      map_smul' := fun c u => by simp }
  change w ∈ LinearMap.ker L
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨i, hi, rfl⟩
  exact hv i hi

private lemma exists_row_basis {ι : Type} {n : ℕ} (a : ι → (Fin n → ℚ)) (S : Finset ι) :
    ∃ (k : ℕ) (σ : Fin k → ι), k ≤ n ∧
      (∀ j, σ j ∈ S) ∧ LinearIndependent ℚ (a ∘ σ) ∧
      Submodule.span ℚ (Set.range (a ∘ σ)) = Submodule.span ℚ (a '' (↑S : Set ι)) := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℚ (a '' (↑S : Set ι))
  let _ : Fintype s := ((S.finite_toSet.image a).subset hs).fintype
  let e := (Fintype.equivFin s).symm
  have hex : ∀ j, ∃ i ∈ S, a i = (e j).1 := fun j => hs (e j).2
  choose σ hσ heq using hex
  have hfun : a ∘ σ = (Subtype.val : s → _) ∘ e := funext heq
  have hcard : Fintype.card s ≤ n := by
    simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
  refine ⟨Fintype.card s, σ, hcard, hσ, hfun ▸ ?_, ?_⟩
  · exact hli.comp _ e.injective
  · rw [hfun, Set.range_comp, e.surjective.range_eq, Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]

private def castMatrix {ι κ : Type} (A : Matrix ι κ ℤ) : Matrix ι κ ℚ :=
  A.map (Int.castRingHom ℚ)

private def affineProjection {ι : Type} {n : ℕ} (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ)
    (S : Finset ι) (y x : Fin n → ℚ) : Prop :=
  (∀ i ∈ S, (castMatrix A *ᵥ x) i = (b i : ℚ)) ∧
  x - y ∈ Submodule.span ℚ ((castMatrix A).row '' (↑S : Set ι))

private def projectionEquations {ι : Type} {n : ℕ} (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ)
    (S : Finset ι) (y x : Fin n → ℚ) : Prop :=
  ∃ (multipliers : S → ℚ),
    (∀ i ∈ S, (castMatrix A *ᵥ x) i = (b i : ℚ)) ∧
      ∀ j, (∑ i : S, multipliers i * (A i.val j : ℚ)) = x j - y j

private lemma projectionEquations_iff {ι : Type} {n : ℕ} (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ)
    (S : Finset ι) (y x : Fin n → ℚ) :
    projectionEquations A b S y x ↔ affineProjection A b S y x := by
  have hspan := Submodule.mem_span_image_finset_iff_exists_fun (R := ℚ)
    (v := (castMatrix A).row) (s := S) (x := x - y)
  constructor
  · rintro ⟨multipliers, hEq, hSpan⟩
    refine ⟨hEq, hspan.mpr ⟨multipliers, ?_⟩⟩
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.row_apply,
      castMatrix, Matrix.map_apply, Int.coe_castRingHom] using hSpan j
  · rintro ⟨hEq, hSpan⟩
    obtain ⟨multipliers, hCombination⟩ := hspan.mp hSpan
    refine ⟨multipliers, hEq, fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.row_apply,
      castMatrix, Matrix.map_apply, Int.coe_castRingHom] using congrFun hCombination j

private lemma affineProjection_unique {ι : Type} {n : ℕ} (A : Matrix ι (Fin n) ℤ)
    (b : ι → ℤ) (S : Finset ι) (y : Fin n → ℚ) :
    ∀ x₁ x₂, affineProjection A b S y x₁ → affineProjection A b S y x₂ → x₁ = x₂ := by
  intro x₁ x₂ h₁ h₂
  let v := x₁ - x₂
  have hv : v ∈ Submodule.span ℚ ((castMatrix A).row '' (↑S : Set ι)) := by
    have hh := Submodule.sub_mem _ h₁.2 h₂.2
    simpa only [sub_sub_sub_cancel_right] using hh
  have ho : ∀ i ∈ S, (castMatrix A).row i ⬝ᵥ v = 0 := by
    intro i hi
    change (castMatrix A *ᵥ (x₁ - x₂)) i = 0
    rw [Matrix.mulVec_sub, Pi.sub_apply, h₁.1 i hi, h₂.1 i hi, sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (row_span_orthogonal _ S ho hv))

private lemma natAbs_cast_rat (a : ℤ) : |(a : ℚ)| = (a.natAbs : ℚ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma abs_gram_bound {n k H : ℕ} (B : Matrix (Fin k) (Fin n) ℤ)
    (hn : n ≤ H) (hB : ∀ i j, (B i j).natAbs ≤ H) :
    ∀ i j, ((B * Bᵀ) i j).natAbs ≤ H ^ 3 := by
  intro i j
  have hrat :
      |((B * Bᵀ) i j : ℚ)| = |(castMatrix B).row i ⬝ᵥ (castMatrix B).row j| := by
    congr 1
    change (castMatrix (B * Bᵀ)) i j = _
    unfold castMatrix
    rw [Matrix.map_mul]
    rfl
  rw [← Nat.cast_le (α := ℚ), ← natAbs_cast_rat, hrat, Nat.cast_pow]
  have hcoord (i) (j) : |((castMatrix B).row i j)| ≤ (H : ℚ) := by
    change |(B i j : ℚ)| ≤ _
    rw [natAbs_cast_rat]
    exact_mod_cast hB i j
  have h := abs_dot_le _ _ (H : ℚ) (H : ℚ) (hcoord i) (hcoord j) (by positivity)
  have hnR : (n : ℚ) ≤ H := by exact_mod_cast hn
  simp only [Fintype.card_fin] at h
  refine h.trans ?_
  calc
    _ ≤ (H : ℚ) * H * H := by gcongr
    _ = _ := by ring

private lemma power_bound_det {k H : ℕ} (G : Matrix (Fin k) (Fin k) ℤ)
    (hk : k ≤ H) (hG : ∀ i j, (G i j).natAbs ≤ H ^ 3) :
    G.det.natAbs ≤ H ^ (4 * k) := by
  refine (det_bound G _ hG).trans ?_
  calc
    _ ≤ H ^ k * (H ^ 3) ^ k :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk k))
    _ = _ := by rw [← mul_pow, ← pow_succ', show 4 = 3 + 1 by rfl, pow_mul]

private lemma projection_near {ι : Type} {n H N : ℕ}
    (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (S : Finset ι) (y : Fin n → ℚ)
    (hn : n ≤ N) (hN : N ≤ H) (hH : 2 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (T : ℚ) (hT : 0 ≤ T)
    (hclose : ∀ i ∈ S, |(castMatrix A *ᵥ y) i - (b i : ℚ)| ≤ T)
    (hsmall : (H : ℚ) ^ (8 * N + 8) * T < 1) :
    ∃ x, affineProjection A b S y x ∧
      (∀ j, |x j - y j| ≤ (H : ℚ) ^ (4 * N + 3) * T) := by
  classical
  obtain ⟨k, σ, hk, hσ, hli, hspan⟩ := exists_row_basis (castMatrix A).row S
  let B : Matrix (Fin k) (Fin n) ℤ := A.submatrix σ id
  let G := B * Bᵀ
  let BR := castMatrix B
  let GR := castMatrix G
  let D := G.det
  let adj := castMatrix G.adjugate
  let b₀ : Fin k → ℤ := b ∘ σ
  have hBR : BR.row = (castMatrix A).row ∘ σ := by
    funext i j
    rfl
  have hGR : GR = BR * BRᵀ := by
    change (B * Bᵀ).map (Int.castRingHom ℚ) = _
    rw [Matrix.map_mul]
    rfl
  have hdet_cast : GR.det = (D : ℚ) := ((Int.castRingHom ℚ).map_det G).symm
  have hD : D ≠ 0 := by
    have hpos : GR.PosDef := by
      have hinj : Function.Injective BRᵀ.mulVec := by
        rwa [Matrix.mulVec_injective_iff, Matrix.col_transpose, hBR]
      have hp := Matrix.PosDef.conjTranspose_mul_self BRᵀ hinj
      rw [hGR]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hp
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
    rw [hdet_cast] at hunit
    intro hd
    simp [hd] at hunit
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hD1 : (1 : ℚ) ≤ |(D : ℚ)| := by exact_mod_cast Int.one_le_abs hD
  have hqprod : GR * adj = (D : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) := by
    have hmap : adj = GR.adjugate := (Int.castRingHom ℚ).map_adjugate G
    rw [hmap, Matrix.mul_adjugate, hdet_cast]
  let lift (r : Fin k → ℚ) : Fin n → ℚ := BRᵀ *ᵥ ((D : ℚ)⁻¹ • (adj *ᵥ r))
  have hlift (r : Fin k → ℚ) : BR *ᵥ lift r = r := by
    change BR *ᵥ (BRᵀ *ᵥ ((D : ℚ)⁻¹ • (adj *ᵥ r))) = r
    rw [Matrix.mulVec_mulVec, ← hGR, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hqprod,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hD0, one_smul]
  let r : Fin k → ℚ := (fun i => (b₀ i : ℚ)) - BR *ᵥ y
  let x := y + lift r
  let x₀ := lift (fun i => (b₀ i : ℚ))
  have hxB : BR *ᵥ x = fun i => (b₀ i : ℚ) := by
    simp [x, Matrix.mulVec_add, hlift, r]
  have hplus (j) : x j - y j = lift r j := by simp [x]
  have hresB (i) : |r i| ≤ T := by
    have h := hclose (σ i) (hσ i)
    change |(BR *ᵥ y) i - (b₀ i : ℚ)| ≤ T at h
    simpa only [r, Pi.sub_apply, abs_sub_comm] using h
  have hkH : k ≤ H := hk.trans (hn.trans hN)
  have hnH : n ≤ H := hn.trans hN
  have hG := abs_gram_bound B hnH (fun i j => hA (σ i) j)
  have hDbd : |(D : ℚ)| ≤ (H : ℚ) ^ (4 * k) := by
    rw [natAbs_cast_rat, ← Nat.cast_pow]
    exact_mod_cast power_bound_det G hkH hG
  have hadj (i j) : |adj i j| ≤ (H : ℚ) ^ (4 * k) := by
    change |(G.adjugate i j : ℚ)| ≤ _
    rw [Matrix.adjugate_apply, natAbs_cast_rat, ← Nat.cast_pow]
    exact_mod_cast power_bound_det (G.updateRow j (Pi.single i 1)) hkH (by
      intro q p
      by_cases h : q = j
      · subst q
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp [Nat.one_le_pow _ _ (by omega : 1 ≤ H)]
      · simpa [Matrix.updateRow_ne h] using hG q p)
  have hHQ : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have hH1 : (1 : ℚ) ≤ H := by linarith
  have hkQ : (k : ℚ) ≤ H := by exact_mod_cast hkH
  have hnpQ : (n : ℚ) ≤ H := by exact_mod_cast hnH
  have hpow (j l : ℕ) (h : j ≤ l) : (H : ℚ) ^ j ≤ (H : ℚ) ^ l :=
    pow_le_pow_right₀ hH1 h
  have haux (i) : |((D : ℚ)⁻¹ • (adj *ᵥ r)) i| ≤
      (H : ℚ) ^ (4 * k + 1) * T := by
    have hh := abs_dot_le (adj.row i) r ((H : ℚ) ^ (4 * k)) T (hadj i) hresB hT
    change |(adj *ᵥ r) i| ≤ _ at hh
    simp only [Fintype.card_fin] at hh
    calc
      _ = |(adj *ᵥ r) i| / |(D : ℚ)| := by simp [smul_eq_mul, div_eq_mul_inv, mul_comm, abs_mul]
      _ ≤ |(adj *ᵥ r) i| := div_le_self (abs_nonneg _) hD1
      _ ≤ (k : ℚ) * (H : ℚ) ^ (4 * k) * T := hh
      _ ≤ (H : ℚ) * (H : ℚ) ^ (4 * k) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkQ (by positivity)) hT
      _ = _ := by rw [pow_succ']
  have hdist (j) : |x j - y j| ≤ (H : ℚ) ^ (4 * N + 3) * T := by
    rw [hplus]
    have h := abs_dot_le (BRᵀ.row j) ((D : ℚ)⁻¹ • (adj *ᵥ r)) (H : ℚ)
      ((H : ℚ) ^ (4 * k + 1) * T) (fun i => by
        change |(B i j : ℚ)| ≤ _
        rw [natAbs_cast_rat]
        exact_mod_cast hA (σ i) j)
      haux (by positivity)
    change |lift r j| ≤ _ at h
    have h' : |lift r j| ≤ (k : ℚ) * (H : ℚ) * ((H : ℚ) ^ (4 * k + 1) * T) := by
      simpa only [Fintype.card_fin] using h
    refine h'.trans ?_
    have hkn : k ≤ N := hk.trans hn
    calc
      _ ≤ (H : ℚ) * H * ((H : ℚ) ^ (4 * k + 1) * T) := by gcongr
      _ = (H : ℚ) ^ (4 * k + 3) * T := by
        rw [show 4 * k + 3 = (4 * k + 1) + 2 by omega, pow_add (H : ℚ) (4 * k + 1) 2, pow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow _ _ (by omega)) hT
  have hliftSpan : lift r ∈ Submodule.span ℚ ((castMatrix A).row '' (↑S : Set ι)) := by
    have hsum : lift r = ∑ i : Fin k, (((D : ℚ)⁻¹ • (adj *ᵥ r)) i) • BR.row i := by
      ext j
      simp only [lift, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨σ i, hσ i, rfl⟩))
  refine ⟨x, ⟨?_, ?_⟩, hdist⟩
  · intro i hi
    have horth : ∀ j : Fin k, BR.row j ⬝ᵥ (x - x₀) = 0 := by
      intro j
      change (BR *ᵥ (x - x₀)) j = 0
      rw [Matrix.mulVec_sub, Pi.sub_apply, hxB]
      simp only [x₀, hlift, sub_self]
    have hm : (castMatrix A).row i ∈ Submodule.span ℚ (BR.row '' (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))) := by
      rw [Finset.coe_univ, Set.image_univ, hBR, hspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hz := row_span_orthogonal BR.row Finset.univ (fun j _ => horth j) hm
    have hsame : (castMatrix A *ᵥ x) i = (castMatrix A *ᵥ x₀) i := by
      change (castMatrix A *ᵥ (x - x₀)) i = 0 at hz
      rwa [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at hz
    let w : Fin n → ℤ := Bᵀ *ᵥ (G.adjugate *ᵥ b₀)
    let e : ℤ := (A *ᵥ w) i - D * b i
    have hw : x₀ = (D : ℚ)⁻¹ • (fun j => (w j : ℚ)) := by
      change BRᵀ *ᵥ ((D : ℚ)⁻¹ • (adj *ᵥ fun i => (b₀ i : ℚ))) = _
      rw [Matrix.mulVec_smul]
      congr 1
      ext j
      change _ = (Int.castRingHom ℚ) ((Bᵀ *ᵥ (G.adjugate *ᵥ b₀)) j)
      rw [RingHom.map_mulVec]
      congr 1
      funext a
      exact ((Int.castRingHom ℚ).map_mulVec G.adjugate b₀ a).symm
    have he : (castMatrix A *ᵥ x) i - (b i : ℚ) = (e : ℚ) / (D : ℚ) := by
      rw [hsame, hw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hp := (Int.castRingHom ℚ).map_mulVec A w i
      change ((A *ᵥ w) i : ℚ) = (castMatrix A *ᵥ fun j => (w j : ℚ)) i at hp
      rw [← hp]
      unfold e
      push_cast
      field_simp
    have harow (j) : |(castMatrix A).row i j| ≤ (H : ℚ) := by
      change |(A i j : ℚ)| ≤ _
      rw [natAbs_cast_rat]
      exact_mod_cast hA i j
    have hdif : |(castMatrix A *ᵥ x) i - (castMatrix A *ᵥ y) i| ≤
        (H : ℚ) ^ (4 * N + 5) * T := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      have h := abs_dot_le ((castMatrix A).row i) (x-y) (H : ℚ)
        ((H : ℚ) ^ (4 * N + 3) * T) harow hdist (by positivity)
      change |(castMatrix A *ᵥ (x - y)) i| ≤ _ at h
      simp only [Fintype.card_fin] at h
      refine h.trans ?_
      calc
        _ ≤ (H : ℚ) * H * ((H : ℚ) ^ (4 * N + 3) * T) := by gcongr
        _ = _ := by
          rw [show 4 * N + 5 = (4 * N + 3) + 2 by omega, pow_add (H : ℚ) (4 * N + 3) 2, pow_two]
          ring
    have hres : |(castMatrix A *ᵥ x) i - (b i : ℚ)| ≤
        ((H : ℚ) ^ (4 * N + 5) + 1) * T := by
      have hh := abs_sub_le ((castMatrix A *ᵥ x) i) ((castMatrix A *ᵥ y) i) (b i : ℚ)
      rw [add_mul, one_mul]
      exact hh.trans (add_le_add hdif (hclose i hi))
    have hres' : |(castMatrix A *ᵥ x) i - (b i : ℚ)| ≤
        (H : ℚ) ^ (4 * N + 6) * T := by
      refine hres.trans (mul_le_mul_of_nonneg_right ?_ hT)
      rw [pow_succ (H : ℚ) (4 * N + 5)]
      have hh := hpow 0 (4*N+5) (Nat.zero_le _)
      simp only [pow_zero] at hh
      calc
        _ ≤ (H : ℚ) ^ (4 * N + 5) + (H : ℚ) ^ (4 * N + 5) := add_le_add_right hh _
        _ = (H : ℚ) ^ (4 * N + 5) * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hHQ (by positivity)
    have hnon : e = 0 := by
      by_contra hne
      have hend : (1 : ℚ) ≤ |(e : ℚ)| := by exact_mod_cast Int.one_le_abs hne
      rw [he, abs_div] at hres'
      have hmul := (div_le_iff₀ (abs_pos.mpr hD0)).mp hres'
      have hcontr : (1 : ℚ) ≤ (H : ℚ) ^ (8 * N + 8) * T := by
        refine hend.trans (hmul.trans ?_)
        calc
          _ ≤ ((H : ℚ) ^ (4 * N + 6) * T) * (H : ℚ) ^ (4 * N) := by
            exact mul_le_mul_of_nonneg_left (hDbd.trans (hpow _ _ (by omega))) (by positivity)
          _ = (H : ℚ) ^ (8 * N + 6) * T := by
            rw [mul_right_comm, ← pow_add]
            congr 2
            omega
          _ ≤ _ := mul_le_mul_of_nonneg_right (hpow _ _ (by omega)) hT
      exact (not_lt_of_ge hcontr) hsmall
    rw [hnon, Int.cast_zero, zero_div, sub_eq_zero] at he
    exact he
  · simpa [x] using hliftSpan

private def admissibleExponent {m : ℕ} (a : Fin m → ℚ) (ε K : ℚ) (k : ℕ) : Prop :=
  k ≤ m ∧ ∀ i, ε * K ^ k < a i → K * (ε * K ^ k) < a i

private lemma exists_admissibleExponent {m : ℕ} (a : Fin m → ℚ) (ε K : ℚ)
    (hε : 0 ≤ ε) (hK : 1 ≤ K) : ∃ k, admissibleExponent a ε K k := by
  classical
  by_contra hn
  have hex (k : Fin (m + 1)) :
      ∃ i, ε * K ^ k.val < a i ∧ a i ≤ K * (ε * K ^ k.val) := by
    have hh : ¬ admissibleExponent a ε K k.val := fun h => hn ⟨k.val, h⟩
    unfold admissibleExponent at hh
    push Not at hh
    exact hh (Nat.lt_succ_iff.mp k.isLt)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro k l heq
    by_contra hne
    have hdisj (k l : Fin (m + 1)) (hkl : k < l) (he : f k = f l) : False := by
      have hk := (hf k).2
      have hl := (hf l).1
      rw [he] at hk
      have hpow : K ^ (k.val + 1) ≤ K ^ l.val := pow_le_pow_right₀ hK (Fin.lt_def.mp hkl)
      have hh := mul_le_mul_of_nonneg_left hpow hε
      rw [pow_succ] at hh
      have heq : ε * (K ^ k.val * K) = K * (ε * K ^ k.val) := by ring
      rw [heq] at hh
      exact (not_lt_of_ge (hk.trans hh)) hl
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hdisj k l hh heq
    · exact hdisj l k hh heq.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma magnitude_ge_size (z : Input) : size z ≤ magnitude z := by
  have h := (size_bounds z).1
  unfold magnitude
  exact Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

private lemma commonDen_le_magnitude (z : Input) : commonDen z ≤ magnitude z :=
  (commonDen_bound z).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by have := (size_bounds z).1; omega) (by decide)))

private lemma integralBound_le_magnitude (z : Input) : integralBound z ≤ magnitude z := by
  have hN := (size_bounds z).1
  unfold integralBound magnitude
  apply Nat.pow_le_pow_right (by decide)
  have h1 : size z ≤ size z ^ 3 := Nat.le_self_pow (by decide) _
  have h2 : 2 ≤ size z ^ 3 := hN.trans h1
  calc
    _ ≤ 2 * size z ^ 3 := by omega
    _ ≤ size z ^ 3 * size z ^ 3 := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

private def gain (z : Input) : ℚ :=
  (magnitude z : ℚ) ^ (8 * size z + 8)

private def scaledPrecision (z : Input) : ℚ := precision z * (commonDen z : ℚ)

private lemma gain_ge_one (z : Input) : 1 ≤ gain z := by
  have h : (1 : ℚ) ≤ (magnitude z : ℚ) := by exact_mod_cast magnitude_pos z
  exact one_le_pow₀ h

private lemma scaledPrecision_pos (z : Input) : 0 < scaledPrecision z :=
  mul_pos (precision_pos z) (by exact_mod_cast commonDen_pos z)

private lemma scaledPrecision_tiny (z : Input) :
    gain z * (scaledPrecision z * gain z ^ z.2.length) < 1 := by
  let N := size z
  let m := z.2.length
  have hn : 2 ≤ N := (size_bounds z).1
  have hm : m ≤ N := (size_bounds z).2.2
  have hpow : 64 ≤ N ^ 6 := Nat.pow_le_pow_left hn 6
  have hbound : 1 + (8 * N + 8) * (m + 1) < N ^ 8 := by
    calc
      _ ≤ 1 + (12 * N) * (2 * N) := Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ ≤ 25 * N ^ 2 := by nlinarith
      _ < N ^ 6 * N ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  have he : N ^ 6 * (1 + (8 * N + 8) * (m + 1)) < N ^ 14 := by
    calc
      _ < N ^ 6 * N ^ 8 := Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      _ = _ := by ring
  have hD : (commonDen z : ℚ) ≤ (magnitude z : ℚ) := by
    exact_mod_cast commonDen_le_magnitude z
  have hrw :
      gain z * (precision z * (magnitude z : ℚ) * gain z ^ m) =
        (magnitude z : ℚ) ^ (1 + (8 * N + 8) * (m + 1)) / (precisionDen z : ℚ) := by
    calc
      _ = ((magnitude z : ℚ) * gain z ^ (m + 1)) / (precisionDen z : ℚ) := by
        rw [pow_succ, precision]
        ring
      _ = _ := by
        unfold gain
        rw [← pow_mul, ← pow_succ']
        rw [Nat.add_comm ((8 * N + 8) * (m + 1)) 1]
  have hNat : magnitude z ^ (1 + (8 * N + 8) * (m + 1)) < precisionDen z := by
    unfold magnitude precisionDen
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) he
  have hpos : (0 : ℚ) < (precisionDen z : ℚ) :=
    Nat.cast_pos.mpr (pow_pos (by decide) _)
  calc
    _ ≤ gain z * (precision z * (magnitude z : ℚ) * gain z ^ m) := by
      unfold scaledPrecision
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (precision_pos z).le)
          (pow_nonneg ((zero_le_one : (0 : ℚ) ≤ 1).trans (gain_ge_one z)) _))
        ((zero_le_one : (0 : ℚ) ≤ 1).trans (gain_ge_one z))
    _ = _ := hrw
    _ < 1 := by
      apply (div_lt_one hpos).mpr
      rw [← Nat.cast_pow]
      exact Nat.cast_lt.mpr hNat

private def exponentTest {m : ℕ} (a : Fin m → ℚ) (ε K : ℚ) (k : ℕ) : Bool :=
  (List.finRange m).all fun i => decide (ε * K ^ k < a i → K * (ε * K ^ k) < a i)

private def threshold {m : ℕ} (a : Fin m → ℚ) (ε K : ℚ) : ℚ :=
  ε * K ^ (((List.range (m + 1)).find? (exponentTest a ε K)).getD 0)

private lemma threshold_spec {m : ℕ} (a : Fin m → ℚ) (ε K : ℚ)
    (hε : 0 ≤ ε) (hK : 1 ≤ K) :
    let T := threshold a ε K
    ε ≤ T ∧ T ≤ ε * K ^ m ∧ ∀ i, T < a i → K * T < a i := by
  have htest (k : ℕ) : exponentTest a ε K k ↔
      ∀ i, ε * K ^ k < a i → K * (ε * K ^ k) < a i := by
    simp only [exponentTest, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
  dsimp only [threshold]
  cases hsearch : (List.range (m + 1)).find? (exponentTest a ε K) with
  | none =>
    obtain ⟨j, hj⟩ := exists_admissibleExponent a ε K hε hK
    exact ((List.find?_eq_none.mp hsearch) j (List.mem_range.mpr (Nat.lt_succ_of_le hj.1))
      ((htest j).mpr hj.2)).elim
  | some k =>
    simp only [Option.getD_some]
    have hk := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hsearch))
    have hk' := (htest k).mp (List.find?_some hsearch)
    refine ⟨?_, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hk) hε, hk'⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hK : 1 ≤ K ^ k) hε

private def coordinateVector (z : Input) (y : List ℚ) : Fin z.1.length → ℚ :=
  fun j => y[j.val]?.getD 0

private def residual (z : Input) (y : List ℚ) (i : Fin z.2.length) : ℚ :=
  (castMatrix (coeffMatrix z) *ᵥ coordinateVector z y) i - (coeffRhs z i : ℚ)

private def roundingThreshold (z : Input) (y : List ℚ) : ℚ :=
  threshold (fun i => |residual z y i|) (scaledPrecision z) (gain z)

private def nearRows (z : Input) (y : List ℚ) : Finset (Fin z.2.length) :=
  Finset.univ.filter fun i => |residual z y i| ≤ roundingThreshold z y

private lemma encodeNat_length_le_of_lt {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  rcases encodeNat_canonical n with h0 | hlast
  · simp [h0]
  · have hpow := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at hpow
    have hlt : 2 ^ ((encodeNat n).length - 1) < 2 ^ k := lt_of_le_of_lt hpow h
    have hlt' : (encodeNat n).length - 1 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega

private lemma bitEncode_int_length_le {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) :
    (bitEncode z).length ≤ 2 * k + 1 := by
  have hdef : bitEncode z = bitEncode (z.toNat, (-z).toNat) := rfl
  rw [hdef, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
  rcases le_or_gt 0 z with hz | hz
  · have hneg : (-z).toNat = 0 := by omega
    have hpos : z.toNat = z.natAbs := by omega
    rw [hneg, encodeNat_zero, List.length_nil, hpos]
    have hl := encodeNat_length_le_of_lt h
    omega
  · have hpos : z.toNat = 0 := by omega
    have hneg : (-z).toNat = z.natAbs := by omega
    rw [hpos, encodeNat_zero, List.length_nil, hneg]
    have hl := encodeNat_length_le_of_lt h
    omega

private lemma int_natAbs_lt_two_pow_bitEncode (z : ℤ) :
    z.natAbs < 2 ^ (bitEncode z).length := by
  have hdef : bitEncode z = bitEncode (z.toNat, (-z).toNat) := rfl
  rw [hdef, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
  have h1 := nat_lt_two_pow_bitEncode z.toNat
  have h2 := nat_lt_two_pow_bitEncode (-z).toNat
  rw [bitEncode_nat_eq] at h1 h2
  rcases le_or_gt 0 z with hz | hz
  · have hpos : z.natAbs = z.toNat := by omega
    rw [hpos]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  · have hneg : z.natAbs = (-z).toNat := by omega
    rw [hneg]
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))

private lemma bitEncode_list_length_le {α : Type} [BitstringEncoding α]
    (xs : List α) (M : ℕ) (h : ∀ x ∈ xs, (bitEncode x).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [add_mul, one_mul]
    omega

private lemma pt_not : IsPolyTime (fun b : Bool => !b) := by
  have h : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h

private lemma pt_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h

private lemma pt_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat) pt_not
  have heq : (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a < b
    · have : ¬(b ≤ a) := by omega
      simp [hab, this]
    · have : b ≤ a := by omega
      simp [hab, this]
  exact heq ▸ h

private lemma pt_eqInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat = p.2.toNat)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat))
      isPolyTime_eqNat
  have h2 : IsPolyTime (fun p : ℤ × ℤ => decide ((-p.1).toNat = (-p.2).toNat)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_eqNat
  have h : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat = p.2.toNat) && decide ((-p.1).toNat = (-p.2).toNat)) :=
    isPolyTime_comp (isPolyTime_pair h1 h2) isPolyTime_and
  have heq : (fun p : ℤ × ℤ => decide (p.1.toNat = p.2.toNat) && decide ((-p.1).toNat = (-p.2).toNat)) =
      (fun p : ℤ × ℤ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · have hne : ¬(a.toNat = b.toNat ∧ (-a).toNat = (-b).toNat) := by omega
      by_cases h1' : a.toNat = b.toNat
      · have h2' : (-a).toNat ≠ (-b).toNat := fun h2' => hne ⟨h1', h2'⟩
        simp [hab, h1', h2']
      · simp [hab, h1']
  exact heq ▸ h

private def exactDivInt (a b : ℤ) : ℤ :=
  let q : ℤ := (a.natAbs / b.natAbs : ℕ)
  if decide (0 < (-a).toNat) != decide (0 < (-b).toNat) then -q else q

private lemma exactDivInt_mul_left (b c : ℤ) (hb : b ≠ 0) :
    exactDivInt (b * c) b = c := by
  unfold exactDivInt
  have hdiv : (b * c).natAbs / b.natAbs = c.natAbs := by
    rw [Int.natAbs_mul, Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr hb)]
  rw [hdiv]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hc_abs : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hc.le
    rcases lt_or_gt_of_ne hb with hbn | hbp
    · have hbc : 0 < b * c := mul_pos_of_neg_of_neg hbn hc
      have h1 : ¬(0 < (-(b * c)).toNat) := by omega
      have h2 : 0 < (-b).toNat := by omega
      simp [h1, h2, hc_abs]
    · have hbc : b * c < 0 := mul_neg_of_pos_of_neg hbp hc
      have h1 : 0 < (-(b * c)).toNat := by omega
      have h2 : ¬(0 < (-b).toNat) := by omega
      simp [h1, h2, hc_abs]
  · simp
  · have hc_abs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
    rcases lt_or_gt_of_ne hb with hbn | hbp
    · have hbc : b * c < 0 := mul_neg_of_neg_of_pos hbn hc
      have h1 : 0 < (-(b * c)).toNat := by omega
      have h2 : 0 < (-b).toNat := by omega
      simp [h1, h2, hc_abs]
    · have hbc : 0 < b * c := mul_pos hbp hc
      have h1 : ¬(0 < (-(b * c)).toNat) := by omega
      have h2 : ¬(0 < (-b).toNat) := by omega
      simp [h1, h2, hc_abs]

private lemma pt_exactDivInt : IsPolyTime (fun p : ℤ × ℤ => exactDivInt p.1 p.2) := by
  have hq : IsPolyTime (fun p : ℤ × ℤ => ((p.1.natAbs / p.2.natAbs : ℕ) : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs)
          (isPolyTime_comp isPolyTime_snd isPolyTime_intNatAbs))
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hneg1 : IsPolyTime (fun p : ℤ × ℤ => decide (0 < (-p.1).toNat)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_comp isPolyTime_fst isPolyTime_intNegToNat))
      pt_ltNat
  have hneg2 : IsPolyTime (fun p : ℤ × ℤ => decide (0 < (-p.2).toNat)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_comp isPolyTime_snd isPolyTime_intNegToNat))
      pt_ltNat
  have hxor : IsPolyTime (fun p : ℤ × ℤ => decide (0 < (-p.1).toNat) != decide (0 < (-p.2).toNat)) := by
    have h := isPolyTime_ite hneg1 (isPolyTime_comp hneg2 pt_not) hneg2
    have heq : (fun p : ℤ × ℤ => if decide (0 < (-p.1).toNat) then !decide (0 < (-p.2).toNat) else decide (0 < (-p.2).toNat)) =
        (fun p : ℤ × ℤ => decide (0 < (-p.1).toNat) != decide (0 < (-p.2).toNat)) := by
      funext p; cases decide (0 < (-p.1).toNat) <;> cases decide (0 < (-p.2).toNat) <;> rfl
    exact heq ▸ h
  exact isPolyTime_ite hxor (isPolyTime_comp hq isPolyTime_negInt) hq

private lemma pt_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have hfold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (acc : ℕ) (_ : α) => acc + 1) 0) := by
    have hstep : IsPolyTime (fun p : (Bool × ℕ) × α => p.1.2 + 1) :=
      isPolyTime_comp (β := ℕ × ℕ)
        (isPolyTime_pair (pt_snd isPolyTime_fst) (isPolyTime_const (1 : ℕ)))
        isPolyTime_addNat
    refine isPolyTime_foldlCtx (α := Bool) (β := ℕ) (γ := α)
      (init := fun _ => (0 : ℕ))
      (step := fun p => p.1.2 + 1)
      (isPolyTime_const 0) hstep
      (Polynomial.X + Polynomial.C 1) ?_
    intro b done rem
    have hval : done.foldl (fun (acc : ℕ) (_ : α) => acc + 1) 0 = done.length := by
      have hgen : ∀ (l : List α) (k : ℕ), l.foldl (fun acc _ => acc + 1) k = k + l.length := by
        intro l; induction l with
        | nil => intro k; simp
        | cons _ tl ih => intro k; simp [ih]; omega
      simpa using hgen done 0
    rw [hval, bitEncode_nat_eq]
    have hlen1 : done.length ≤ (done ++ rem).length := by simp
    have hlen2 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length :=
      list_length_le_bitEncode_length _
    have hlen3 : (bitEncode (done ++ rem)).length ≤ (bitEncode (b, done ++ rem)).length := by
      rw [bitEncode_pair, List.length_append]; omega
    have hlt : done.length < 2 ^ (done.length + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have hle := encodeNat_length_le_of_lt hlt
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hcomp := isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) (isPolyTime_id (α := List α))) hfold
  have heq : (fun xs : List α => xs.foldl (fun acc _ => acc + 1) 0) = (fun xs : List α => xs.length) := by
    funext xs
    have hgen : ∀ (l : List α) (k : ℕ), l.foldl (fun acc _ => acc + 1) k = k + l.length := by
      intro l; induction l with
      | nil => intro k; simp
      | cons _ tl ih => intro k; simp [ih]; omega
    simpa using hgen xs 0
  exact heq ▸ hcomp

private lemma pt_filterCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter fun b => p (x, b)) := by
  have h1 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_id hf) isPolyTime_distribRight
  have h2 : IsPolyTime (fun q : α × β => if p q then [q.2] else []) :=
    isPolyTime_ite hp (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (isPolyTime_const [])
  have h3 := isPolyTime_comp h1 (isPolyTime_flatMap h2)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap (fun q => if p q then [q.2] else [])) =
      (fun x => (f x).filter fun b => p (x, b)) := by
    funext x
    induction f x with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.filter_cons]
      cases p (x, b) <;> simp [ih]
  exact heq ▸ h3

private def intDot (a b : List ℤ) : ℤ :=
  (List.range a.length).foldl (fun acc j => acc + a[j]?.getD 0 * b[j]?.getD 0) 0

private lemma intDot_eq_sum {n : ℕ} (a b : List ℤ) (ha : a.length = n) :
    intDot a b = ∑ j : Fin n, a[j.val]?.getD 0 * b[j.val]?.getD 0 := by
  unfold intDot
  rw [ha]
  suffices ∀ k : ℕ, (List.range k).foldl (fun acc j => acc + a[j]?.getD 0 * b[j]?.getD 0) 0 =
      ∑ j : Fin k, a[j.val]?.getD 0 * b[j.val]?.getD 0 from this n
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

private lemma pt_intDot : IsPolyTime (fun p : List ℤ × List ℤ => intDot p.1 p.2) := by
  have hfold : IsPolyTime (fun p : (List ℤ × List ℤ) × List ℕ =>
      p.2.foldl (fun acc j => acc + p.1.1[j]?.getD 0 * p.1.2[j]?.getD 0) 0) := by
    have hstep : IsPolyTime (fun q : ((List ℤ × List ℤ) × ℤ) × ℕ =>
        q.1.2 + q.1.1.1[q.2]?.getD 0 * q.1.1.2[q.2]?.getD 0) := by
      have hid : IsPolyTime (id : (((List ℤ × List ℤ) × ℤ) × ℕ) → _) := isPolyTime_id
      have ha := isPolyTime_comp (isPolyTime_pair (pt_fst (pt_fst (pt_fst hid))) (pt_snd hid))
        (isPolyTime_listGetD (0 : ℤ))
      have hb := isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst (pt_fst hid))) (pt_snd hid))
        (isPolyTime_listGetD (0 : ℤ))
      have hmul := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulInt
      exact isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst hid)) hmul) isPolyTime_addInt
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℤ)) hstep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 1) ?_
    intro ⟨a, b⟩ done rem
    let N := (bitEncode ((a, b), done ++ rem)).length
    have hNa : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hNb : (bitEncode b).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hNdone : done.length ≤ N := by
      have h1 : done.length ≤ (done ++ rem).length := by simp
      have h2 := list_length_le_bitEncode_length (done ++ rem)
      have h3 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hterm : ∀ j : ℕ, (a[j]?.getD 0 * b[j]?.getD 0).natAbs < 2 ^ (2 * N) := by
      intro j
      have h1 : (a[j]?.getD 0).natAbs < 2 ^ N := by
        by_cases hj : j < a.length
        · rw [List.getElem?_eq_getElem hj, Option.getD_some]
          have hmem : a[j] ∈ a := List.getElem_mem hj
          exact lt_of_lt_of_le (int_natAbs_lt_two_pow_bitEncode _)
            (Nat.pow_le_pow_right (by decide) ((elem_bitEncode_le_list_bitEncode hmem).trans hNa))
        · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj), Option.getD_none]
          exact pow_pos (by decide) _
      have h2 : (b[j]?.getD 0).natAbs < 2 ^ N := by
        by_cases hj : j < b.length
        · rw [List.getElem?_eq_getElem hj, Option.getD_some]
          have hmem : b[j] ∈ b := List.getElem_mem hj
          exact lt_of_lt_of_le (int_natAbs_lt_two_pow_bitEncode _)
            (Nat.pow_le_pow_right (by decide) ((elem_bitEncode_le_list_bitEncode hmem).trans hNb))
        · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj), Option.getD_none]
          exact pow_pos (by decide) _
      rw [Int.natAbs_mul, show 2 * N = N + N by omega, pow_add]
      exact Nat.mul_lt_mul'' h1 h2
    have hsum : ∀ (l : List ℕ) (acc : ℤ),
        (l.foldl (fun s j => s + a[j]?.getD 0 * b[j]?.getD 0) acc).natAbs ≤
          acc.natAbs + l.length * 2 ^ (2 * N) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons j tl ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (acc + a[j]?.getD 0 * b[j]?.getD 0)
        have h2 := Int.natAbs_add_le acc (a[j]?.getD 0 * b[j]?.getD 0)
        have h3 := (hterm j).le
        rw [Nat.succ_mul]
        omega
    have hbd := hsum done 0
    simp only [Int.natAbs_zero, zero_add] at hbd
    have hlt : (done.foldl (fun s j => s + a[j]?.getD 0 * b[j]?.getD 0) 0).natAbs < 2 ^ (3 * N) := by
      calc _ ≤ done.length * 2 ^ (2 * N) := hbd
        _ ≤ N * 2 ^ (2 * N) := Nat.mul_le_mul_right _ hNdone
        _ < 2 ^ N * 2 ^ (2 * N) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (pow_pos (by decide) _)
        _ = 2 ^ (3 * N) := by rw [← pow_add]; congr 1; omega
    have hlen := bitEncode_int_length_le hlt
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hidx : IsPolyTime (fun p : List ℤ × List ℤ => List.range p.1.length) :=
    isPolyTime_comp (β := List ℤ) isPolyTime_fst isPolyTime_listIndices
  exact isPolyTime_comp (isPolyTime_pair isPolyTime_id hidx) hfold

private def gramMatrix (rows : List (List ℤ)) : List (List ℤ) :=
  rows.map fun r1 => rows.map fun r2 => intDot r1 r2

private lemma pt_gramMatrix : IsPolyTime gramMatrix := by
  have hinner : IsPolyTime (fun p : List (List ℤ) × List ℤ =>
      p.1.map fun r2 => intDot p.2 r2) := by
    have hstep : IsPolyTime (fun q : (List (List ℤ) × List ℤ) × List ℤ => intDot q.1.2 q.2) :=
      isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) isPolyTime_snd) pt_intDot
    exact isPolyTime_mapCtx isPolyTime_fst hstep
  exact isPolyTime_mapCtx isPolyTime_id hinner

private def replaceCol (M : List (List ℤ)) (colIdx : ℕ) (v : List ℤ) : List (List ℤ) :=
  (List.range M.length).map fun i =>
    let row := M[i]?.getD []
    (List.range row.length).map fun j =>
      if decide (j = colIdx) then v[i]?.getD 0 else row[j]?.getD 0

private lemma pt_replaceCol :
    IsPolyTime (fun p : (List (List ℤ) × ℕ) × List ℤ => replaceCol p.1.1 p.1.2 p.2) := by
  have hidxM : IsPolyTime (fun p : (List (List ℤ) × ℕ) × List ℤ => List.range p.1.1.length) :=
    isPolyTime_comp (β := List (List ℤ)) (pt_fst isPolyTime_fst) isPolyTime_listIndices
  have hrow : IsPolyTime (fun q : ((List (List ℤ) × ℕ) × List ℤ) × ℕ =>
      let row := q.1.1.1[q.2]?.getD []
      (List.range row.length).map fun j =>
        if decide (j = q.1.1.2) then q.1.2[q.2]?.getD 0 else row[j]?.getD 0) := by
    have hgetRow : IsPolyTime (fun q : ((List (List ℤ) × ℕ) × List ℤ) × ℕ => q.1.1.1[q.2]?.getD []) :=
      isPolyTime_comp (isPolyTime_pair (pt_fst (pt_fst isPolyTime_fst)) isPolyTime_snd)
        (isPolyTime_listGetD ([] : List ℤ))
    have hidxRow : IsPolyTime (fun q : ((List (List ℤ) × ℕ) × List ℤ) × ℕ =>
        List.range (q.1.1.1[q.2]?.getD []).length) :=
      isPolyTime_comp (β := List ℤ) hgetRow isPolyTime_listIndices
    have hentry : IsPolyTime (fun r : (((List (List ℤ) × ℕ) × List ℤ) × ℕ) × ℕ =>
        if decide (r.2 = r.1.1.1.2) then r.1.1.2[r.1.2]?.getD 0
        else (r.1.1.1.1[r.1.2]?.getD [])[r.2]?.getD 0) := by
      have hc : IsPolyTime (fun r : (((List (List ℤ) × ℕ) × List ℤ) × ℕ) × ℕ =>
          decide (r.2 = r.1.1.1.2)) :=
        isPolyTime_comp (isPolyTime_pair isPolyTime_snd (pt_snd (pt_fst (pt_fst isPolyTime_fst))))
          isPolyTime_eqNat
      have ht : IsPolyTime (fun r : (((List (List ℤ) × ℕ) × List ℤ) × ℕ) × ℕ =>
          r.1.1.2[r.1.2]?.getD 0) :=
        isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst isPolyTime_fst)) (pt_snd isPolyTime_fst))
          (isPolyTime_listGetD (0 : ℤ))
      have he : IsPolyTime (fun r : (((List (List ℤ) × ℕ) × List ℤ) × ℕ) × ℕ =>
          (r.1.1.1.1[r.1.2]?.getD [])[r.2]?.getD 0) :=
        isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hgetRow) isPolyTime_snd)
          (isPolyTime_listGetD (0 : ℤ))
      exact isPolyTime_ite hc ht he
    exact isPolyTime_mapCtx hidxRow hentry
  exact isPolyTime_mapCtx hidxM hrow

/- ### Fraction-free (Bareiss) integer determinant -/

private def normalizeSq (rows : List (List ℤ)) : List (List ℤ) :=
  let idxs := List.range rows.length
  idxs.map fun i =>
    let row := rows[i]?.getD []
    idxs.map fun j => row[j]?.getD 0

private lemma pt_normalizeSq : IsPolyTime normalizeSq := by
  have hidxs : IsPolyTime (fun rows : List (List ℤ) => List.range rows.length) :=
    isPolyTime_listIndices
  have hrow : IsPolyTime (fun p : List (List ℤ) × ℕ =>
      let row := p.1[p.2]?.getD []
      (List.range p.1.length).map fun j => row[j]?.getD 0) := by
    have hidxs' : IsPolyTime (fun p : List (List ℤ) × ℕ => List.range p.1.length) :=
      isPolyTime_comp (β := List (List ℤ)) isPolyTime_fst isPolyTime_listIndices
    have hentry : IsPolyTime (fun q : (List (List ℤ) × ℕ) × ℕ =>
        (q.1.1[q.1.2]?.getD [])[q.2]?.getD 0) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp isPolyTime_fst (isPolyTime_listGetD ([] : List ℤ)))
          isPolyTime_snd)
        (isPolyTime_listGetD (0 : ℤ))
    exact isPolyTime_mapCtx hidxs' hentry
  exact isPolyTime_mapCtx hidxs hrow

private abbrev BareissCore := (List (List ℤ) × ℤ) × (ℤ × Bool)
private abbrev BareissState := BareissCore × ℕ

private def bareissFindPivot (idxs : List ℕ) (A : List (List ℤ)) (p : ℕ) : ℕ × Bool :=
  idxs.foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
    if acc.2 then acc
    else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
    else acc) (0, false)

private lemma bareissFindPivot_spec {r : ℕ} (A : List (List ℤ)) (p : ℕ) :
    let res := bareissFindPivot (List.range r) A p
    (res.2 = true → p ≤ res.1 ∧ res.1 < r ∧ (A[res.1]?.getD [])[p]?.getD 0 ≠ 0) ∧
    (res.2 = false → ∀ i < r, p ≤ i → (A[i]?.getD [])[p]?.getD 0 = 0) := by
  unfold bareissFindPivot
  suffices ∀ k : ℕ,
      let res := (List.range k).foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
        if acc.2 then acc
        else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
        else acc) (0, false)
      (res.2 = true → p ≤ res.1 ∧ res.1 < k ∧ (A[res.1]?.getD [])[p]?.getD 0 ≠ 0) ∧
      (res.2 = false → ∀ i < k, p ≤ i → (A[i]?.getD [])[p]?.getD 0 = 0) from this r
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res := (List.range k).foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
      if acc.2 then acc
      else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
      else acc) (0, false)
    cases h2 : res.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : p ≤ k ∧ (A[k]?.getD [])[p]?.getD 0 ≠ 0
      · have hb : (decide (p ≤ k) && !decide ((A[k]?.getD [])[p]?.getD 0 = 0)) = true := by
          simp [hcond.1, hcond.2]
        rw [hb]; simp only [↓reduceIte, true_implies, Bool.true_eq_false, false_implies, and_true]
        exact ⟨hcond.1, Nat.lt_succ_self k, hcond.2⟩
      · have hb : (decide (p ≤ k) && !decide ((A[k]?.getD [])[p]?.getD 0 = 0)) = false := by
          by_cases hp : p ≤ k
          · have hz : (A[k]?.getD [])[p]?.getD 0 = 0 := by
              by_contra hne; exact hcond ⟨hp, hne⟩
            simp [hp, hz]
          · simp [hp]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, h2, false_implies, true_and, true_implies]
        intro i hi hpi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ih.2 h2 i hlt hpi
        · by_contra hne; exact hcond ⟨hpi, hne⟩
    · simp only [↓reduceIte, h2, true_implies, Bool.true_eq_false, false_implies, and_true]
      obtain ⟨h1, hlt, hne⟩ := ih.1 h2
      exact ⟨h1, Nat.lt_succ_of_lt hlt, hne⟩

private lemma pt_bareissFindPivot :
    IsPolyTime (fun q : (List (List ℤ) × ℕ) × List ℕ => bareissFindPivot q.2 q.1.1 q.1.2) := by
  have hstep : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) =>
      if s.1.2.2 then s.1.2
      else if decide (s.1.1.2 ≤ s.2) && !decide ((s.1.1.1[s.2]?.getD [])[s.1.1.2]?.getD 0 = 0)
        then (s.2, true)
      else s.1.2) := by
    have hacc : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) => s.1.2) :=
      pt_snd isPolyTime_fst
    have hc1 : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) => s.1.2.2) :=
      pt_snd hacc
    have hple : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) =>
        decide (s.1.1.2 ≤ s.2)) :=
      isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst isPolyTime_fst)) isPolyTime_snd) isPolyTime_leNat
    have hentry : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) =>
        (s.1.1.1[s.2]?.getD [])[s.1.1.2]?.getD 0) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_pair (pt_fst (pt_fst isPolyTime_fst)) isPolyTime_snd)
            (isPolyTime_listGetD ([] : List ℤ)))
          (pt_snd (pt_fst isPolyTime_fst)))
        (isPolyTime_listGetD (0 : ℤ))
    have hne : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) =>
        !decide ((s.1.1.1[s.2]?.getD [])[s.1.1.2]?.getD 0 = 0)) :=
      isPolyTime_comp
        (isPolyTime_comp (isPolyTime_pair hentry (isPolyTime_const (0 : ℤ))) pt_eqInt)
        pt_not
    have hc2 := isPolyTime_comp (isPolyTime_pair hple hne) isPolyTime_and
    have hnew : IsPolyTime (fun s : (((List (List ℤ) × ℕ) × (ℕ × Bool)) × ℕ) => (s.2, true)) :=
      isPolyTime_pair isPolyTime_snd (isPolyTime_const true)
    exact isPolyTime_ite hc1 hacc (isPolyTime_ite hc2 hnew hacc)
  refine isPolyTime_foldlCtx (isPolyTime_const (0, false)) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
  intro ⟨A, p⟩ done rem
  have hinv : ∀ (l : List ℕ) (acc : ℕ × Bool),
      (acc.1 = 0 ∨ acc.1 ∈ l → True) →
      (l.foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
        if acc.2 then acc
        else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
        else acc) acc).1 = acc.1 ∨
      (l.foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
        if acc.2 then acc
        else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
        else acc) acc).1 ∈ l := by
    intro l; induction l with
    | nil => intro acc _; exact Or.inl rfl
    | cons i tl ih =>
      intro acc _
      simp only [List.foldl_cons]
      set acc' := if acc.2 then acc
        else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
        else acc
      rcases ih acc' (fun _ => trivial) with h1 | h2
      · rw [h1]
        by_cases h1' : acc.2
        · simp [acc', h1']
        · by_cases h2' : decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0)
          · simp [acc', h1', h2']
          · simp [acc', h1', h2']
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  set res := done.foldl (fun (acc : ℕ × Bool) (i : ℕ) =>
    if acc.2 then acc
    else if decide (p ≤ i) && !decide ((A[i]?.getD [])[p]?.getD 0 = 0) then (i, true)
    else acc) (0, false)
  have hres1 : (bitEncode res.1).length ≤ (bitEncode ((A, p), done ++ rem)).length := by
    rcases hinv done (0, false) (fun _ => trivial) with h0 | hmem
    · rw [h0, bitEncode_nat_eq, encodeNat_zero]; simp
    · have hm : res.1 ∈ done ++ rem := List.mem_append_left rem hmem
      have h1 := elem_bitEncode_le_list_bitEncode hm
      have h2 : (bitEncode (done ++ rem)).length ≤ (bitEncode ((A, p), done ++ rem)).length := by
        rw [bitEncode_pair, List.length_append]; omega
      exact h1.trans h2
  have hres2 : (bitEncode res.2).length ≤ 1 := by
    cases res.2 <;> decide
  have hres_len : (bitEncode res).length = 2 * (bitEncode res.1).length + 1 + (bitEncode res.2).length := by
    rcases res with ⟨r1, r2⟩
    rw [bitEncode_pair, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private def bareissCoreStep (idxs : List ℕ) (st : BareissCore) (p : ℕ) : BareissCore :=
  let A := st.1.1
  let prev := st.1.2
  let sign := st.2.1
  let isZero := st.2.2
  if isZero then st
  else
    let pivInfo := bareissFindPivot idxs A p
    if !pivInfo.2 then ((A, prev), (sign, true))
    else
      let q := pivInfo.1
      let A1 := idxs.map fun i =>
        if decide (i = p) then A[q]?.getD []
        else if decide (i = q) then A[p]?.getD []
        else A[i]?.getD []
      let sign1 := if decide (p = q) then sign else -sign
      let piv := (A1[p]?.getD [])[p]?.getD 0
      let A2 := idxs.map fun i =>
        if decide (p < i) then
          idxs.map fun j =>
            if decide (p < j) then
              exactDivInt
                (piv * (A1[i]?.getD [])[j]?.getD 0 -
                  (A1[i]?.getD [])[p]?.getD 0 * (A1[p]?.getD [])[j]?.getD 0)
                prev
            else 0
        else A1[i]?.getD []
      ((A2, piv), (sign1, false))

private def bareissStep (rows : List (List ℤ)) (st : BareissState) : BareissState :=
  let p := st.2
  if decide (rows.length ≤ p) then st
  else (bareissCoreStep (List.range rows.length) st.1 p, p + 1)

private def bareissDet (rows : List (List ℤ)) : ℤ :=
  let initSt : BareissState := (((normalizeSq rows, 1), (1, false)), 0)
  let finalSt := rows.foldl (fun st _ => bareissStep rows st) initSt
  if finalSt.1.2.2 then 0 else finalSt.1.2.1 * finalSt.1.1.2

private def leadSub {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (p : ℕ) (hp : p ≤ r) :
    Matrix (Fin p) (Fin p) ℤ :=
  fun a b => M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩

private def borderSub {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (p : ℕ) (hp : p ≤ r)
    (i j : Fin r) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
  fun a b =>
    let row : Fin r := if h : a.val < p then ⟨a.val, by omega⟩ else i
    let col : Fin r := if h : b.val < p then ⟨b.val, by omega⟩ else j
    M row col

private def splitFin {p k : ℕ} : Fin (p + k) ≃ Fin p ⊕ Fin k where
  toFun a := if h : a.val < p then Sum.inl ⟨a.val, h⟩ else Sum.inr ⟨a.val - p, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨p + b.val, by omega⟩
  left_inv a := by
    by_cases h : a.val < p
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
  right_inv x := by
    rcases x with a | b
    · simp [a.isLt]
    · have h : ¬(p + b.val < p) := by omega
      simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma borderSub_cast_det_eq_schur {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (p : ℕ) (hp : p ≤ r) (i j : Fin r)
    (P : Matrix (Fin p) (Fin p) ℚ) (hP : P = castMatrix (leadSub M p hp)) [Invertible P]
    (u : Matrix (Fin p) (Fin 1) ℚ) (hu : u = fun a _ => (M ⟨a.val, by omega⟩ j : ℚ))
    (v : Matrix (Fin 1) (Fin p) ℚ) (hv : v = fun _ b => (M i ⟨b.val, by omega⟩ : ℚ))
    (w : Matrix (Fin 1) (Fin 1) ℚ) (hw : w = fun _ _ => (M i j : ℚ)) :
    ((borderSub M p hp i j).det : ℚ) = P.det * ((w - v * ⅟P * u) 0 0) := by
  have hcast : ((borderSub M p hp i j).det : ℚ) = (castMatrix (borderSub M p hp i j)).det :=
    (Int.castRingHom ℚ).map_det (borderSub M p hp i j)
  rw [hcast]
  have hsub : castMatrix (borderSub M p hp i j) =
      (Matrix.fromBlocks P u v w).submatrix
        (splitFin (p := p) (k := 1)) (splitFin (p := p) (k := 1)) := by
    ext a b
    subst hP hu hv hw
    simp only [castMatrix, Matrix.map_apply, Int.coe_castRingHom, borderSub, Matrix.submatrix_apply,
      splitFin, Equiv.coe_fn_mk]
    by_cases ha : a.val < p <;> by_cases hb : b.val < p <;> simp only [ha, hb, ↓reduceDIte] <;> rfl
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁ P u v w, Matrix.det_fin_one]

private lemma sylvester_border {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (p : ℕ) (hp : p < r) (i j : Fin r)
    (hprev : (leadSub M p hp.le).det ≠ 0) :
    (leadSub M p hp.le).det * (borderSub M (p + 1) hp i j).det =
      (borderSub M p hp.le ⟨p, hp⟩ ⟨p, hp⟩).det * (borderSub M p hp.le i j).det -
      (borderSub M p hp.le i ⟨p, hp⟩).det * (borderSub M p hp.le ⟨p, hp⟩ j).det := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  let P := castMatrix (leadSub M p hp.le)
  have hPdet : P.det = ((leadSub M p hp.le).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (leadSub M p hp.le)).symm
  have : Invertible P.det := invertibleOfNonzero (by rw [hPdet]; exact_mod_cast hprev)
  have : Invertible P := Matrix.invertibleOfDetInvertible P
  let rowIdx : Fin 2 → Fin r := fun a => if a = 0 then ⟨p, hp⟩ else i
  let colIdx : Fin 2 → Fin r := fun b => if b = 0 then ⟨p, hp⟩ else j
  let U : Matrix (Fin p) (Fin 2) ℚ := fun a b => (M ⟨a.val, by omega⟩ (colIdx b) : ℚ)
  let V : Matrix (Fin 2) (Fin p) ℚ := fun a b => (M (rowIdx a) ⟨b.val, by omega⟩ : ℚ)
  let W : Matrix (Fin 2) (Fin 2) ℚ := fun a b => (M (rowIdx a) (colIdx b) : ℚ)
  let S : Matrix (Fin 2) (Fin 2) ℚ := W - V * ⅟P * U
  have h2 : ((borderSub M (p + 1) hp i j).det : ℚ) = P.det * S.det := by
    have hcast : ((borderSub M (p + 1) hp i j).det : ℚ) =
        (castMatrix (borderSub M (p + 1) hp i j)).det :=
      (Int.castRingHom ℚ).map_det (borderSub M (p + 1) hp i j)
    rw [hcast]
    have hsub : castMatrix (borderSub M (p + 1) hp i j) =
        (Matrix.fromBlocks P U V W).submatrix (splitFin (p := p) (k := 2)) (splitFin (p := p) (k := 2)) := by
      ext a b
      simp only [castMatrix, Matrix.map_apply, Int.coe_castRingHom, borderSub, Matrix.submatrix_apply,
        splitFin, Equiv.coe_fn_mk]
      by_cases ha : a.val < p <;> by_cases hb : b.val < p
      · have ha1 : a.val < p + 1 := by omega
        have hb1 : b.val < p + 1 := by omega
        simp only [ha, hb, ha1, hb1, ↓reduceDIte]; rfl
      · have ha1 : a.val < p + 1 := by omega
        by_cases hb1 : b.val < p + 1
        · have hbe : (⟨b.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have hsub0 : (⟨b.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          simp only [ha, hb, ha1, hb1, ↓reduceDIte, hsub0]
          change (M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ) = U ⟨a.val, ha⟩ 0
          simp [U, colIdx, hbe]
        · have hsub1 : (⟨b.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          simp only [ha, hb, ha1, hb1, ↓reduceDIte]
          change (M ⟨a.val, by omega⟩ j : ℚ) = U ⟨a.val, ha⟩ ⟨b.val - p, by omega⟩
          simp [U, colIdx, hsub1]
      · have hb1 : b.val < p + 1 := by omega
        by_cases ha1 : a.val < p + 1
        · have hae : (⟨a.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have hsub0 : (⟨a.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          simp only [ha, hb, ha1, hb1, ↓reduceDIte, hsub0]
          change (M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ) = V 0 ⟨b.val, hb⟩
          simp [V, rowIdx, hae]
        · have hsub1 : (⟨a.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          simp only [ha, hb, ha1, hb1, ↓reduceDIte]
          change (M i ⟨b.val, by omega⟩ : ℚ) = V ⟨a.val - p, by omega⟩ ⟨b.val, hb⟩
          simp [V, rowIdx, hsub1]
      · by_cases ha1 : a.val < p + 1 <;> by_cases hb1 : b.val < p + 1
        · have hae : (⟨a.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have hbe : (⟨b.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have ha0 : (⟨a.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          have hb0 : (⟨b.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          simp only [ha, hb, ha1, hb1, ↓reduceDIte, ha0, hb0]
          change (M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ) = W 0 0
          simp [W, rowIdx, colIdx, hae, hbe]
        · have hae : (⟨a.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have ha0 : (⟨a.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          have hb1' : (⟨b.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          simp only [ha, hb, ha1, hb1, ↓reduceDIte, ha0]
          change (M ⟨a.val, by omega⟩ j : ℚ) = W 0 ⟨b.val - p, by omega⟩
          simp [W, rowIdx, colIdx, hae, hb1']
        · have hbe : (⟨b.val, by omega⟩ : Fin r) = ⟨p, hp⟩ := Fin.ext (by dsimp; omega)
          have ha1' : (⟨a.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          have hb0 : (⟨b.val - p, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
          simp only [ha, hb, ha1, hb1, ↓reduceDIte, hb0]
          change (M i ⟨b.val, by omega⟩ : ℚ) = W ⟨a.val - p, by omega⟩ 0
          simp [W, rowIdx, colIdx, ha1', hbe]
        · have ha1' : (⟨a.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          have hb1' : (⟨b.val - p, by omega⟩ : Fin 2) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; dsimp at this; omega
          simp only [ha, hb, ha1, hb1, ↓reduceDIte]
          change (M i j : ℚ) = W ⟨a.val - p, by omega⟩ ⟨b.val - p, by omega⟩
          simp [W, rowIdx, colIdx, ha1', hb1']
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁]
  have h1 (a b : Fin 2) :
      ((borderSub M p hp.le (rowIdx a) (colIdx b)).det : ℚ) = P.det * S a b := by
    let u1 : Matrix (Fin p) (Fin 1) ℚ := fun x _ => (M ⟨x.val, by omega⟩ (colIdx b) : ℚ)
    let v1 : Matrix (Fin 1) (Fin p) ℚ := fun _ y => (M (rowIdx a) ⟨y.val, by omega⟩ : ℚ)
    let w1 : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => (M (rowIdx a) (colIdx b) : ℚ)
    rw [borderSub_cast_det_eq_schur M p hp.le (rowIdx a) (colIdx b) P rfl u1 rfl v1 rfl w1 rfl]
    congr 1
  have h00 := h1 0 0
  have h11 := h1 1 1
  have h10 := h1 1 0
  have h01 := h1 0 1
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [rowIdx, colIdx, ↓reduceIte, hne10] at h00 h11 h10 h01
  rw [← hPdet, h2, h00, h11, h10, h01, Matrix.det_fin_two]
  ring

private lemma det_zero_of_border_col_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (p : ℕ) (hp : p < r)
    (hprev : (leadSub M p hp.le).det ≠ 0)
    (hcol : ∀ q : Fin r, p ≤ q.val → (borderSub M p hp.le q ⟨p, hp⟩).det = 0) :
    M.det = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero]
  have hMcast : (M.det : ℚ) = (castMatrix M).det := (Int.castRingHom ℚ).map_det M
  rw [hMcast]
  let P := castMatrix (leadSub M p hp.le)
  have hPdet : P.det = ((leadSub M p hp.le).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (leadSub M p hp.le)).symm
  have hPne : P.det ≠ 0 := by rw [hPdet]; exact_mod_cast hprev
  have : Invertible P.det := invertibleOfNonzero hPne
  have : Invertible P := Matrix.invertibleOfDetInvertible P
  let k := r - p
  have hk : p + k = r := by omega
  have hk0 : 0 < k := by omega
  let e : Fin r ≃ Fin p ⊕ Fin k := (finCongr hk.symm).trans (splitFin (p := p) (k := k))
  let U : Matrix (Fin p) (Fin k) ℚ := fun a b => (M ⟨a.val, by omega⟩ ⟨p + b.val, by omega⟩ : ℚ)
  let V : Matrix (Fin k) (Fin p) ℚ := fun a b => (M ⟨p + a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ)
  let W : Matrix (Fin k) (Fin k) ℚ := fun a b => (M ⟨p + a.val, by omega⟩ ⟨p + b.val, by omega⟩ : ℚ)
  have hsub : castMatrix M = (Matrix.fromBlocks P U V W).submatrix e e := by
    ext a b
    simp only [castMatrix, Matrix.map_apply, Int.coe_castRingHom, Matrix.submatrix_apply, e,
      Equiv.trans_apply, finCongr_apply, splitFin, Equiv.coe_fn_mk, Fin.val_cast]
    by_cases ha : a.val < p <;> by_cases hb : b.val < p
    · simp only [ha, hb, ↓reduceDIte]; rfl
    · simp only [ha, hb, ↓reduceDIte]
      change (M a b : ℚ) = (M ⟨a.val, by omega⟩ ⟨p + (b.val - p), by omega⟩ : ℚ)
      congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [ha, hb, ↓reduceDIte]
      change (M a b : ℚ) = (M ⟨p + (a.val - p), by omega⟩ ⟨b.val, by omega⟩ : ℚ)
      congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [ha, hb, ↓reduceDIte]
      change (M a b : ℚ) = (M ⟨p + (a.val - p), by omega⟩ ⟨p + (b.val - p), by omega⟩ : ℚ)
      congr 2 <;> exact Fin.ext (by dsimp; omega)
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁]
  have hcol0 : ∀ a : Fin k, (W - V * ⅟P * U) a ⟨0, hk0⟩ = 0 := by
    intro a
    let u1 : Matrix (Fin p) (Fin 1) ℚ := fun x _ => (M ⟨x.val, by omega⟩ ⟨p, hp⟩ : ℚ)
    let v1 : Matrix (Fin 1) (Fin p) ℚ := fun _ y => (M ⟨p + a.val, by omega⟩ ⟨y.val, by omega⟩ : ℚ)
    let w1 : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => (M ⟨p + a.val, by omega⟩ ⟨p, hp⟩ : ℚ)
    have h0 : ((borderSub M p hp.le ⟨p + a.val, by omega⟩ ⟨p, hp⟩).det : ℚ) = 0 := by
      exact_mod_cast hcol ⟨p + a.val, by omega⟩ (by dsimp; omega)
    rw [borderSub_cast_det_eq_schur M p hp.le ⟨p + a.val, by omega⟩ ⟨p, hp⟩ P rfl u1 rfl v1 rfl w1 rfl] at h0
    have heq : (W - V * ⅟P * U) a ⟨0, hk0⟩ = (w1 - v1 * ⅟P * u1) 0 0 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, U, V, W, u1, v1, w1, add_zero]
      rfl
    rw [← heq] at h0
    exact (mul_eq_zero.mp h0).resolve_left hPne
  rw [Matrix.det_eq_zero_of_column_eq_zero (A := W - V * ⅟P * U) ⟨0, hk0⟩ hcol0, mul_zero]

private def BareissInv {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (B : ℕ) (p : ℕ) (hp : p ≤ r)
    (st : BareissCore) : Prop :=
  st.1.1.length = r ∧
  (∀ i : Fin r, (st.1.1[i.val]?.getD []).length = r) ∧
  (∀ i j : Fin r, ((st.1.1[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ r.factorial * B ^ r) ∧
  st.1.2.natAbs ≤ r.factorial * B ^ r ∧
  (st.2.1 = 1 ∨ st.2.1 = -1) ∧
  (st.2.2 = true → M.det = 0) ∧
  (st.2.2 = false →
    ∃ σ : Equiv.Perm (Fin r),
      let M' := M.submatrix σ id
      st.2.1 * M'.det = M.det ∧
      st.1.2 = (leadSub M' p hp).det ∧
      st.1.2 ≠ 0 ∧
      ∀ i j : Fin r, p ≤ i.val → p ≤ j.val →
        (st.1.1[i.val]?.getD [])[j.val]?.getD 0 = (borderSub M' p hp i j).det)

private lemma det_sub_bound {r k B : ℕ} (hk : k ≤ r) (hB1 : 1 ≤ B)
    (N : Matrix (Fin k) (Fin k) ℤ) (hN : ∀ i j, (N i j).natAbs ≤ B) :
    N.det.natAbs ≤ r.factorial * B ^ r := by
  refine (det_bound N B hN).trans ?_
  exact Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right hB1 hk)

private lemma bareissCoreStep_inv {r B p : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hp : p < r) (hB1 : 1 ≤ B) (hM : ∀ i j, (M i j).natAbs ≤ B)
    (st : BareissCore) (hinv : BareissInv M B p hp.le st) :
    BareissInv M B (p + 1) hp (bareissCoreStep (List.range r) st p) := by
  rcases st with ⟨⟨A, prev⟩, ⟨sign, isZero⟩⟩
  obtain ⟨hAlen, hArow, hAbd, hprevbd, hsign, hzero, hnonzero⟩ := hinv
  unfold bareissCoreStep
  dsimp only
  cases isZero
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨σ, hdet, hprev_eq, hprev_ne, hborder⟩ := hnonzero rfl
    set M' := M.submatrix σ id
    have hM'bd : ∀ i j, (M' i j).natAbs ≤ B := fun i j => hM (σ i) j
    have hpiv := bareissFindPivot_spec (r := r) A p
    set pivInfo := bareissFindPivot (List.range r) A p
    cases hpiv2 : pivInfo.2
    · simp only [Bool.not_false, ↓reduceIte]
      refine ⟨hAlen, hArow, hAbd, hprevbd, hsign, ?_, fun h => by cases h⟩
      intro _
      have hcol : ∀ q : Fin r, p ≤ q.val → (borderSub M' p hp.le q ⟨p, hp⟩).det = 0 := by
        intro q hqp
        rw [← hborder q ⟨p, hp⟩ hqp le_rfl]
        exact hpiv.2 hpiv2 q.val q.isLt hqp
      have hM'0 := det_zero_of_border_col_zero M' p hp (hprev_eq ▸ hprev_ne) hcol
      rw [← hdet, hM'0, mul_zero]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpq, hqr, hqne⟩ := hpiv.1 hpiv2
      set q := pivInfo.1
      let τ : Equiv.Perm (Fin r) := Equiv.swap ⟨p, hp⟩ ⟨q, hqr⟩
      let M'' := M'.submatrix τ id
      let A1 := (List.range r).map fun i =>
        if decide (i = p) then A[q]?.getD []
        else if decide (i = q) then A[p]?.getD []
        else A[i]?.getD []
      let sign1 : ℤ := if decide (p = q) then sign else -sign
      let piv : ℤ := (A1[p]?.getD [])[p]?.getD 0
      let A2 := (List.range r).map fun i =>
        if decide (p < i) then
          (List.range r).map fun j =>
            if decide (p < j) then
              exactDivInt
                (piv * (A1[i]?.getD [])[j]?.getD 0 -
                  (A1[i]?.getD [])[p]?.getD 0 * (A1[p]?.getD [])[j]?.getD 0)
                prev
            else 0
        else A1[i]?.getD []
      have hA1_row (i : Fin r) : A1[i.val]?.getD [] = A[(τ i).val]?.getD [] := by
        simp only [A1, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
        by_cases hip : i.val = p
        · have hi : i = ⟨p, hp⟩ := Fin.ext hip
          simp [hip, hi, τ]
        · by_cases hiq : i.val = q
          · have hi : i = ⟨q, hqr⟩ := Fin.ext hiq
            simp [hip, hiq, hi, τ]
            intro hqp; rw [hqp]
          · have h1 : i ≠ ⟨p, hp⟩ := fun h => hip (congrArg Fin.val h)
            have h2 : i ≠ ⟨q, hqr⟩ := fun h => hiq (congrArg Fin.val h)
            simp [hip, hiq, τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hA1_len (i : Fin r) : (A1[i.val]?.getD []).length = r := by
        rw [hA1_row i]; exact hArow (τ i)
      have hA1_bd (i j : Fin r) : ((A1[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ r.factorial * B ^ r := by
        rw [hA1_row i]; exact hAbd (τ i) j
      have hlead_eq : leadSub M'' p hp.le = leadSub M' p hp.le := by
        ext a b
        have h1 : (⟨a.val, by omega⟩ : Fin r) ≠ ⟨p, hp⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨a.val, by omega⟩ : Fin r) ≠ ⟨q, hqr⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [M'', leadSub, τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hborder_swap (i j : Fin r) : borderSub M'' p hp.le i j = borderSub M' p hp.le (τ i) j := by
        ext a b
        simp only [borderSub, M'', Matrix.submatrix_apply, id_eq]
        by_cases ha : a.val < p
        · have h1 : (⟨a.val, by omega⟩ : Fin r) ≠ ⟨p, hp⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨a.val, by omega⟩ : Fin r) ≠ ⟨q, hqr⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [ha, τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp [ha]
      have hA1_border (i j : Fin r) (hi : p ≤ i.val) (hj : p ≤ j.val) :
          (A1[i.val]?.getD [])[j.val]?.getD 0 = (borderSub M'' p hp.le i j).det := by
        rw [hA1_row i, hborder_swap]
        have hτi : p ≤ (τ i).val := by
          by_cases h1 : i = ⟨p, hp⟩
          · subst h1; simp [τ, hpq]
          · by_cases h2 : i = ⟨q, hqr⟩
            · subst h2; simp [τ]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
        exact hborder (τ i) j hτi hj
      have hpiv_eq : piv = (leadSub M'' (p + 1) hp).det := by
        have h1 := hA1_border ⟨p, hp⟩ ⟨p, hp⟩ le_rfl le_rfl
        change piv = (borderSub M'' p hp.le ⟨p, hp⟩ ⟨p, hp⟩).det at h1
        rw [h1]
        congr 1
        ext a b
        simp only [borderSub, leadSub]
        by_cases ha : a.val < p <;> by_cases hb : b.val < p
        · simp [ha, hb]
        · have hbe : b.val = p := by omega
          simp [ha, hb, hbe]
        · have hae : a.val = p := by omega
          simp [ha, hb, hae]
        · have hae : a.val = p := by omega
          have hbe : b.val = p := by omega
          simp [ha, hb, hae, hbe]
      have hpiv_ne : piv ≠ 0 := by
        change (A1[p]?.getD [])[p]?.getD 0 ≠ 0
        rw [hA1_row ⟨p, hp⟩]
        simpa [τ] using hqne
      have hM''_bd : ∀ i j, (M'' i j).natAbs ≤ B := fun i j => hM'bd (τ i) j
      have hA2_entry (i j : Fin r) (hi : p < i.val) (hj : p < j.val) :
          (A2[i.val]?.getD [])[j.val]?.getD 0 = (borderSub M'' (p + 1) hp i j).det := by
        simp only [A2, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          decide_eq_true_eq, hi, ↓reduceIte, List.getElem?_range j.isLt, hj]
        have hsylv := sylvester_border M'' p hp i j (by rw [hlead_eq, ← hprev_eq]; exact hprev_ne)
        rw [hlead_eq, ← hprev_eq] at hsylv
        rw [← hA1_border ⟨p, hp⟩ ⟨p, hp⟩ le_rfl le_rfl,
            ← hA1_border i j hi.le hj.le,
            ← hA1_border i ⟨p, hp⟩ hi.le le_rfl,
            ← hA1_border ⟨p, hp⟩ j le_rfl hj.le] at hsylv
        change prev * (borderSub M'' (p + 1) hp i j).det =
          piv * (A1[i.val]?.getD [])[j.val]?.getD 0 -
          (A1[i.val]?.getD [])[p]?.getD 0 * (A1[p]?.getD [])[j.val]?.getD 0 at hsylv
        rw [← hsylv]
        exact exactDivInt_mul_left prev _ hprev_ne
      change BareissInv M B (p + 1) hp ((A2, piv), (sign1, false))
      refine ⟨?_, ?_, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
      · simp [A2]
      · intro i
        simp only [A2, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
        by_cases hi : p < i.val
        · simp [hi]
        · simp only [decide_eq_true_eq, hi, ↓reduceIte]; exact hA1_len i
      · intro i j
        by_cases hi : p < i.val
        · by_cases hj : p < j.val
          · rw [hA2_entry i j hi hj]
            have hle : p + 1 + 1 ≤ r := by omega
            exact det_sub_bound hle hB1 _ (fun a b => hM''_bd _ _)
          · simp [A2, hi, hj]
        · simp only [A2, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
            Option.getD_some, decide_eq_true_eq, hi, ↓reduceIte]
          exact hA1_bd i j
      · rw [hpiv_eq]
        exact det_sub_bound hp hB1 _ (fun a b => hM''_bd _ _)
      · by_cases heq : p = q
        · simp [sign1, heq, hsign]
        · rcases hsign with rfl | rfl <;> simp [sign1, heq]
      · intro _
        refine ⟨σ * τ, ?_, hpiv_eq, hpiv_ne, ?_⟩
        · change sign1 * (M.submatrix (σ * τ) id).det = M.det
          have hsub : M.submatrix (σ * τ) id = M'' := by
            ext a b; rfl
          rw [hsub]
          have hperm : M''.det = (Equiv.Perm.sign τ : ℤ) * M'.det := Matrix.det_permute τ M'
          rw [hperm]
          by_cases heq : p = q
          · have hτ1 : τ = 1 := by
              have hfin : (⟨p, hp⟩ : Fin r) = ⟨q, hqr⟩ := Fin.ext heq
              rw [show τ = Equiv.swap ⟨p, hp⟩ ⟨q, hqr⟩ from rfl, hfin, Equiv.swap_self]
              rfl
            simp [sign1, heq, hτ1, hdet]
          · have hne : (⟨p, hp⟩ : Fin r) ≠ ⟨q, hqr⟩ := fun h => heq (congrArg Fin.val h)
            have hτs : (Equiv.Perm.sign τ : ℤ) = -1 := by
              rw [Equiv.Perm.sign_swap hne]; rfl
            simp only [sign1, decide_eq_true_eq, heq, ↓reduceIte, hτs]
            linarith [hdet]
        · intro i j hi hj
          have hsub : M.submatrix (σ * τ) id = M'' := by ext a b; rfl
          rw [hsub]
          exact hA2_entry i j hi hj
  · simp only [↓reduceIte]
    exact ⟨hAlen, hArow, hAbd, hprevbd, hsign, hzero, fun h => by cases h⟩

private lemma BareissInv_cast {r B p1 p2 : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    {h1 : p1 ≤ r} {h2 : p2 ≤ r} {st : BareissCore} (heq : p1 = p2)
    (h : BareissInv M B p1 h1 st) : BareissInv M B p2 h2 st := by
  subst heq; exact h

private lemma bareissStep_foldl_inv (rows : List (List ℤ)) (B : ℕ) (hB1 : 1 ≤ B)
    (hrows : ∀ i : Fin rows.length, ∀ j : Fin rows.length,
      ((rows[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ B)
    (done : List (List ℤ)) :
    let r := rows.length
    let M : Matrix (Fin r) (Fin r) ℤ := fun i j => (rows[i.val]?.getD [])[j.val]?.getD 0
    let initSt : BareissState := (((normalizeSq rows, 1), (1, false)), 0)
    let st := done.foldl (fun s _ => bareissStep rows s) initSt
    st.2 = min done.length r ∧ BareissInv M B (min done.length r) (Nat.min_le_right _ _) st.1 := by
  intro r M initSt
  induction done using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.zero_min, initSt, true_and]
    refine ⟨by simp [normalizeSq, r], ?_, ?_, ?_, Or.inl rfl, (fun h => by cases h), ?_⟩
    · intro i; simp [normalizeSq, r, i.isLt]
    · intro i j
      have hi : i.val < rows.length := i.isLt
      have hj : j.val < rows.length := j.isLt
      simp only [normalizeSq, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some, List.getElem?_range hj]
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega)
      calc ((rows[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ B := hrows i j
        _ = 1 * B ^ 1 := by simp
        _ ≤ r.factorial * B ^ r := Nat.mul_le_mul (Nat.factorial_pos r) (Nat.pow_le_pow_right hB1 hr1)
    · simp only [Int.natAbs_one]
      exact Nat.mul_pos (Nat.factorial_pos r) (pow_pos (by omega) r)
    · intro _
      refine ⟨1, ?_, ?_, one_ne_zero, ?_⟩
      · dsimp only
        have hsub1 : M.submatrix (1 : Equiv.Perm (Fin r)) id = M := by ext a b; rfl
        rw [hsub1, one_mul]
      · dsimp only
        rw [Matrix.det_isEmpty]
      · intro i j _ _
        have hi : i.val < rows.length := i.isLt
        have hj : j.val < rows.length := j.isLt
        simp only [normalizeSq, List.getElem?_map, List.getElem?_range hi, Option.map_some,
          Option.getD_some, List.getElem?_range hj]
        have h1 : (borderSub (M.submatrix (1 : Equiv.Perm (Fin r)) id) 0 (Nat.zero_le r) i j).det = M i j := by
          change (borderSub (M.submatrix (1 : Equiv.Perm (Fin r)) id) 0 (Nat.zero_le r) i j : Matrix (Fin 1) (Fin 1) ℤ).det = M i j
          rw [Matrix.det_fin_one]
          rfl
        rw [h1]
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    set st := xs.foldl (fun s _ => bareissStep rows s) initSt
    obtain ⟨hp, hinv⟩ := ih
    unfold bareissStep
    by_cases hlt : xs.length < r
    · have hmin1 : min xs.length r = xs.length := Nat.min_eq_left hlt.le
      have hmin2 : min (xs.length + 1) r = xs.length + 1 := Nat.min_eq_left hlt
      have hp' : st.2 = xs.length := hp.trans hmin1
      have hinv' : BareissInv M B xs.length hlt.le st.1 := BareissInv_cast hmin1 hinv
      have hnot : ¬(rows.length ≤ xs.length) := by omega
      simp only [hp', decide_eq_true_eq, hnot, ↓reduceIte, hmin2, true_and]
      exact bareissCoreStep_inv M hlt hB1 hrows st.1 hinv'
    · have hmin1 : min xs.length r = r := Nat.min_eq_right (Nat.le_of_not_lt hlt)
      have hmin2 : min (xs.length + 1) r = r := Nat.min_eq_right (by omega)
      have hp' : st.2 = r := hp.trans hmin1
      have hge : rows.length ≤ r := le_rfl
      simp only [hp', decide_eq_true_eq, hge, ↓reduceIte, hmin2, true_and]
      exact BareissInv_cast hmin1 hinv

private lemma bareissDet_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (rows : List (List ℤ))
    (hr : rows.length = r)
    (hM : ∀ i j : Fin r, (rows[i.val]?.getD [])[j.val]?.getD 0 = M i j) :
    bareissDet rows = M.det := by
  subst hr
  let B := 1 + Finset.univ.sup (fun p : Fin rows.length × Fin rows.length => (M p.1 p.2).natAbs)
  have hB1 : 1 ≤ B := by omega
  have hrows : ∀ i j : Fin rows.length, ((rows[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ B := by
    intro i j
    rw [hM i j]
    have hle : (M i j).natAbs ≤ Finset.univ.sup (fun p : Fin rows.length × Fin rows.length => (M p.1 p.2).natAbs) :=
      Finset.le_sup (f := fun p : Fin rows.length × Fin rows.length => (M p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    omega
  have hinv := (bareissStep_foldl_inv rows B hB1 hrows rows).2
  simp only [Nat.min_self] at hinv
  have hMeq : (fun i j : Fin rows.length => (rows[i.val]?.getD [])[j.val]?.getD 0) = M := by
    funext i j; exact hM i j
  rw [hMeq] at hinv
  unfold bareissDet
  set finalSt := rows.foldl (fun st _ => bareissStep rows st) (((normalizeSq rows, 1), (1, false)), 0)
  change (if finalSt.1.2.2 then 0 else finalSt.1.2.1 * finalSt.1.1.2) = M.det
  obtain ⟨_, _, _, _, _, hzero, hnonzero⟩ := hinv
  cases hz : finalSt.1.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨σ, hdet, hprev, _, _⟩ := hnonzero hz
    have hlead : leadSub (M.submatrix σ id) rows.length le_rfl = M.submatrix σ id := by
      ext a b; rfl
    rw [hprev, hlead, hdet]
  · simp only [↓reduceIte]
    exact (hzero hz).symm

private lemma pt_bareissStep :
    IsPolyTime (fun q : (List (List ℤ) × BareissState) × List ℤ => bareissStep q.1.1 q.1.2) := by
  have hcore : IsPolyTime (fun x : List (List ℤ) × BareissState => bareissStep x.1 x.2) := by
    have hidxs : IsPolyTime (fun x : List (List ℤ) × BareissState => List.range x.1.length) :=
      isPolyTime_comp (β := List (List ℤ)) isPolyTime_fst isPolyTime_listIndices
    have hrlen : IsPolyTime (fun x : List (List ℤ) × BareissState => x.1.length) :=
      isPolyTime_comp isPolyTime_fst pt_listLength
    have hp : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.2) :=
      pt_snd isPolyTime_snd
    have hdone : IsPolyTime (fun x : List (List ℤ) × BareissState => decide (x.1.length ≤ x.2.2)) :=
      isPolyTime_comp (isPolyTime_pair hrlen hp) isPolyTime_leNat
    have hst1 : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.1) :=
      pt_fst isPolyTime_snd
    have hA : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.1.1.1) :=
      pt_fst (pt_fst hst1)
    have hprev : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.1.1.2) :=
      pt_snd (pt_fst hst1)
    have hsign : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.1.2.1) :=
      pt_fst (pt_snd hst1)
    have hisZero : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.1.2.2) :=
      pt_snd (pt_snd hst1)
    have hpivInfo : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2) :=
      isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hA hp) hidxs) pt_bareissFindPivot
    have hnotFound : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        !(bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).2) :=
      isPolyTime_comp (pt_snd hpivInfo) pt_not
    have hq : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        (bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).1) :=
      pt_fst hpivInfo
    have hA1 : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        let q := (bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).1
        (List.range x.1.length).map fun i =>
          if decide (i = x.2.2) then x.2.1.1.1[q]?.getD []
          else if decide (i = q) then x.2.1.1.1[x.2.2]?.getD []
          else x.2.1.1.1[i]?.getD []) := by
      have hrow : IsPolyTime (fun y : (List (List ℤ) × BareissState) × ℕ =>
          let q := (bareissFindPivot (List.range y.1.1.length) y.1.2.1.1.1 y.1.2.2).1
          if decide (y.2 = y.1.2.2) then y.1.2.1.1.1[q]?.getD []
          else if decide (y.2 = q) then y.1.2.1.1.1[y.1.2.2]?.getD []
          else y.1.2.1.1.1[y.2]?.getD []) := by
        have hq' := isPolyTime_comp (isPolyTime_fst (β := ℕ)) hq
        have hA' := isPolyTime_comp (isPolyTime_fst (β := ℕ)) hA
        have hp' := isPolyTime_comp (isPolyTime_fst (β := ℕ)) hp
        have hc1 := isPolyTime_comp (isPolyTime_pair isPolyTime_snd hp') isPolyTime_eqNat
        have hc2 := isPolyTime_comp (isPolyTime_pair isPolyTime_snd hq') isPolyTime_eqNat
        have hrq := isPolyTime_comp (isPolyTime_pair hA' hq') (isPolyTime_listGetD ([] : List ℤ))
        have hrp := isPolyTime_comp (isPolyTime_pair hA' hp') (isPolyTime_listGetD ([] : List ℤ))
        have hri := isPolyTime_comp (isPolyTime_pair hA' isPolyTime_snd) (isPolyTime_listGetD ([] : List ℤ))
        exact isPolyTime_ite hc1 hrq (isPolyTime_ite hc2 hrp hri)
      exact isPolyTime_mapCtx hidxs hrow
    have hsign1 : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        if decide (x.2.2 = (bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).1)
        then x.2.1.2.1 else -x.2.1.2.1) :=
      isPolyTime_ite (isPolyTime_comp (isPolyTime_pair hp hq) isPolyTime_eqNat)
        hsign (isPolyTime_comp hsign isPolyTime_negInt)
    have hpiv : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        let A1 := (List.range x.1.length).map fun i =>
          let q := (bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).1
          if decide (i = x.2.2) then x.2.1.1.1[q]?.getD []
          else if decide (i = q) then x.2.1.1.1[x.2.2]?.getD []
          else x.2.1.1.1[i]?.getD []
        (A1[x.2.2]?.getD [])[x.2.2]?.getD 0) :=
      isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_pair hA1 hp) (isPolyTime_listGetD ([] : List ℤ))) hp)
        (isPolyTime_listGetD (0 : ℤ))
    -- Pack `(idxs, A1, p, piv, prev)` to compute `A2` cleanly
    let pack := fun x : List (List ℤ) × BareissState =>
      let q := (bareissFindPivot (List.range x.1.length) x.2.1.1.1 x.2.2).1
      let A1 := (List.range x.1.length).map fun i =>
        if decide (i = x.2.2) then x.2.1.1.1[q]?.getD []
        else if decide (i = q) then x.2.1.1.1[x.2.2]?.getD []
        else x.2.1.1.1[i]?.getD []
      ((List.range x.1.length, A1), (x.2.2, ((A1[x.2.2]?.getD [])[x.2.2]?.getD 0, x.2.1.1.2)))
    have hpack : IsPolyTime pack :=
      isPolyTime_pair (isPolyTime_pair hidxs hA1) (isPolyTime_pair hp (isPolyTime_pair hpiv hprev))
    have hA2_from_pack : IsPolyTime (fun P : (List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ)) =>
        P.1.1.map fun i =>
          if decide (P.2.1 < i) then
            P.1.1.map fun j =>
              if decide (P.2.1 < j) then
                exactDivInt
                  (P.2.2.1 * (P.1.2[i]?.getD [])[j]?.getD 0 -
                    (P.1.2[i]?.getD [])[P.2.1]?.getD 0 * (P.1.2[P.2.1]?.getD [])[j]?.getD 0)
                  P.2.2.2
              else 0
          else P.1.2[i]?.getD []) := by
      have hrow2 : IsPolyTime (fun Q : ((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ =>
          if decide (Q.1.2.1 < Q.2) then
            Q.1.1.1.map fun j =>
              if decide (Q.1.2.1 < j) then
                exactDivInt
                  (Q.1.2.2.1 * (Q.1.1.2[Q.2]?.getD [])[j]?.getD 0 -
                    (Q.1.1.2[Q.2]?.getD [])[Q.1.2.1]?.getD 0 * (Q.1.1.2[Q.1.2.1]?.getD [])[j]?.getD 0)
                  Q.1.2.2.2
              else 0
          else Q.1.1.2[Q.2]?.getD []) := by
        have hpi : IsPolyTime (fun Q : ((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ =>
            decide (Q.1.2.1 < Q.2)) :=
          isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd isPolyTime_fst)) isPolyTime_snd) pt_ltNat
        have hrowi : IsPolyTime (fun Q : ((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ =>
            Q.1.1.2[Q.2]?.getD []) :=
          isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst isPolyTime_fst)) isPolyTime_snd)
            (isPolyTime_listGetD ([] : List ℤ))
        have hidxsQ : IsPolyTime (fun Q : ((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ =>
            Q.1.1.1) := pt_fst (pt_fst isPolyTime_fst)
        have hentry2 : IsPolyTime (fun R : (((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ) × ℕ =>
            if decide (R.1.1.2.1 < R.2) then
              exactDivInt
                (R.1.1.2.2.1 * (R.1.1.1.2[R.1.2]?.getD [])[R.2]?.getD 0 -
                  (R.1.1.1.2[R.1.2]?.getD [])[R.1.1.2.1]?.getD 0 *
                  (R.1.1.1.2[R.1.1.2.1]?.getD [])[R.2]?.getD 0)
                R.1.1.2.2.2
            else 0) := by
          have hR : IsPolyTime (id : ((((List ℕ × List (List ℤ)) × (ℕ × (ℤ × ℤ))) × ℕ) × ℕ) → _) :=
            isPolyTime_id
          have hpR := pt_fst (pt_snd (pt_fst (pt_fst hR)))
          have hpivR := pt_fst (pt_snd (pt_snd (pt_fst (pt_fst hR))))
          have hprevR := pt_snd (pt_snd (pt_snd (pt_fst (pt_fst hR))))
          have hA1R := pt_snd (pt_fst (pt_fst (pt_fst hR)))
          have hiR := pt_snd (pt_fst hR)
          have hjR := pt_snd hR
          have hpj := isPolyTime_comp (isPolyTime_pair hpR hjR) pt_ltNat
          have hAi := isPolyTime_comp (isPolyTime_pair hA1R hiR) (isPolyTime_listGetD ([] : List ℤ))
          have hAp := isPolyTime_comp (isPolyTime_pair hA1R hpR) (isPolyTime_listGetD ([] : List ℤ))
          have hAij := isPolyTime_comp (isPolyTime_pair hAi hjR) (isPolyTime_listGetD (0 : ℤ))
          have hAip := isPolyTime_comp (isPolyTime_pair hAi hpR) (isPolyTime_listGetD (0 : ℤ))
          have hApj := isPolyTime_comp (isPolyTime_pair hAp hjR) (isPolyTime_listGetD (0 : ℤ))
          have ht1 := isPolyTime_comp (isPolyTime_pair hpivR hAij) isPolyTime_mulInt
          have ht2 := isPolyTime_comp (isPolyTime_pair hAip hApj) isPolyTime_mulInt
          have hdiff := isPolyTime_comp (isPolyTime_pair ht1 ht2) isPolyTime_subInt
          have hdiv := isPolyTime_comp (isPolyTime_pair hdiff hprevR) pt_exactDivInt
          exact isPolyTime_ite hpj hdiv (isPolyTime_const (0 : ℤ))
        exact isPolyTime_ite hpi (isPolyTime_mapCtx hidxsQ hentry2) hrowi
      exact isPolyTime_mapCtx (pt_fst isPolyTime_fst) hrow2
    have hA2 := isPolyTime_comp hpack hA2_from_pack
    have hcoreRes : IsPolyTime (fun x : List (List ℤ) × BareissState =>
        bareissCoreStep (List.range x.1.length) x.2.1 x.2.2) :=
      isPolyTime_ite hisZero hst1
        (isPolyTime_ite hnotFound
          (isPolyTime_pair (isPolyTime_pair hA hprev) (isPolyTime_pair hsign (isPolyTime_const true)))
          (isPolyTime_pair (isPolyTime_pair hA2 hpiv) (isPolyTime_pair hsign1 (isPolyTime_const false))))
    have hp1 : IsPolyTime (fun x : List (List ℤ) × BareissState => x.2.2 + 1) :=
      isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair hp (isPolyTime_const (1 : ℕ))) isPolyTime_addNat
    exact isPolyTime_ite hdone isPolyTime_snd (isPolyTime_pair hcoreRes hp1)
  exact isPolyTime_comp isPolyTime_fst hcore

private lemma pt_bareissDet : IsPolyTime bareissDet := by
  have hinit : IsPolyTime (fun rows : List (List ℤ) =>
      ((((normalizeSq rows, (1 : ℤ)), ((1 : ℤ), false)), (0 : ℕ)) : BareissState)) :=
    isPolyTime_pair
      (isPolyTime_pair (isPolyTime_pair pt_normalizeSq (isPolyTime_const (1 : ℤ)))
        (isPolyTime_pair (isPolyTime_const (1 : ℤ)) (isPolyTime_const false)))
      (isPolyTime_const (0 : ℕ))
  have hfold : IsPolyTime (fun p : List (List ℤ) × List (List ℤ) =>
      p.2.foldl (fun st _ => bareissStep p.1 st)
        ((((normalizeSq p.1, (1 : ℤ)), ((1 : ℤ), false)), (0 : ℕ)) : BareissState)) := by
    refine isPolyTime_foldlCtx hinit pt_bareissStep
      (Polynomial.C 256 * Polynomial.X ^ 4 + Polynomial.C 256 * Polynomial.X ^ 3 +
        Polynomial.C 256 * Polynomial.X ^ 2 + Polynomial.C 256 * Polynomial.X + Polynomial.C 256) ?_
    intro rows done rem
    let N := (bitEncode (rows, done ++ rem)).length
    have hNrows : (bitEncode rows).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrN : rows.length ≤ N := (list_length_le_bitEncode_length rows).trans hNrows
    have hrows_bd : ∀ i j : Fin rows.length,
        ((rows[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ 2 ^ N := by
      intro i j
      rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]
      by_cases hj : j.val < rows[i.val].length
      · rw [List.getElem?_eq_getElem hj, Option.getD_some]
        have hm1 : rows[i.val] ∈ rows := List.getElem_mem i.isLt
        have hm2 : rows[i.val][j.val] ∈ rows[i.val] := List.getElem_mem hj
        have hlen : (bitEncode rows[i.val][j.val]).length ≤ N :=
          ((elem_bitEncode_le_list_bitEncode hm2).trans (elem_bitEncode_le_list_bitEncode hm1)).trans hNrows
        exact (int_natAbs_lt_two_pow_bitEncode _).le.trans (Nat.pow_le_pow_right (by decide) hlen)
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj), Option.getD_none]
        exact Nat.zero_le _
    set st := done.foldl (fun s _ => bareissStep rows s) (((normalizeSq rows, 1), (1, false)), 0)
    have hinv := bareissStep_foldl_inv rows (2 ^ N) (Nat.one_le_two_pow) hrows_bd done
    obtain ⟨hp_eq, hAlen, hArow, hAbd, hprevbd, hsign, _, _⟩ := hinv
    change st.2 = min done.length rows.length at hp_eq
    change st.1.1.1.length = rows.length at hAlen
    change ∀ i : Fin rows.length, (st.1.1.1[i.val]?.getD []).length = rows.length at hArow
    change ∀ i j : Fin rows.length,
      ((st.1.1.1[i.val]?.getD [])[j.val]?.getD 0).natAbs ≤ rows.length.factorial * (2 ^ N) ^ rows.length at hAbd
    change st.1.1.2.natAbs ≤ rows.length.factorial * (2 ^ N) ^ rows.length at hprevbd
    change st.1.2.1 = 1 ∨ st.1.2.1 = -1 at hsign
    have hfact_lt : rows.length.factorial * (2 ^ N) ^ rows.length < 2 ^ (2 * N * N + 1) := by
      have h1 : rows.length.factorial ≤ rows.length ^ rows.length := Nat.factorial_le_pow _
      have h2 : rows.length ^ rows.length ≤ (2 ^ N) ^ rows.length :=
        Nat.pow_le_pow_left (hrN.trans Nat.lt_two_pow_self.le) _
      calc rows.length.factorial * (2 ^ N) ^ rows.length
          ≤ (2 ^ N) ^ rows.length * (2 ^ N) ^ rows.length := Nat.mul_le_mul_right _ (h1.trans h2)
        _ = 2 ^ (2 * N * rows.length) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (2 * N * N) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hrN)
        _ < 2 ^ (2 * N * N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    let K := 2 * (2 * N * N + 1) + 1
    have hentry_len : ∀ row ∈ st.1.1.1, ∀ z ∈ row, (bitEncode z).length ≤ K := by
      intro row hrow z hz
      obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hrow
      obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hz
      have hi' : i < rows.length := by omega
      have hj' : j < rows.length := by
        have hlen := hArow ⟨i, hi'⟩
        rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hi] at hlen
        omega
      have hbd := hAbd ⟨i, hi'⟩ ⟨j, hj'⟩
      rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hi,
          List.getElem?_eq_getElem hj_lt, Option.getD_some, hj] at hbd
      exact bitEncode_int_length_le (lt_of_le_of_lt hbd hfact_lt)
    have hrow_len : ∀ row ∈ st.1.1.1, (bitEncode row).length ≤ N * (2 * K + 1) := by
      intro row hrow
      obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hrow
      have hi' : i < rows.length := by omega
      have hlen := hArow ⟨i, hi'⟩
      rw [List.getElem?_eq_getElem hi_lt, Option.getD_some, hi] at hlen
      exact (bitEncode_list_length_le row K (hentry_len row hrow)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hA_len : (bitEncode st.1.1.1).length ≤ N * (2 * (N * (2 * K + 1)) + 1) :=
      (bitEncode_list_length_le st.1.1.1 (N * (2 * K + 1)) hrow_len).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hprev_len : (bitEncode st.1.1.2).length ≤ K :=
      bitEncode_int_length_le (lt_of_le_of_lt hprevbd hfact_lt)
    have hsign_len : (bitEncode st.1.2.1).length ≤ 3 := by
      rcases hsign with h1 | h1 <;> rw [h1] <;> decide
    have hbool_len : (bitEncode st.1.2.2).length ≤ 1 := by
      cases st.1.2.2 <;> decide
    have hp_len : (bitEncode st.2).length ≤ N := by
      rw [hp_eq, bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt (lt_of_le_of_lt (Nat.min_le_right _ _) (lt_of_le_of_lt hrN Nat.lt_two_pow_self))
    have hst_len : (bitEncode st).length ≤
        256 * N ^ 4 + 256 * N ^ 3 + 256 * N ^ 2 + 256 * N + 256 := by
      have h1 : (bitEncode st).length =
          2 * (2 * (2 * (bitEncode st.1.1.1).length + 1 + (bitEncode st.1.1.2).length) + 1 +
            (2 * (bitEncode st.1.2.1).length + 1 + (bitEncode st.1.2.2).length)) + 1 +
          (bitEncode st.2).length := by
        rcases st with ⟨⟨⟨A', prev'⟩, ⟨sign', isZero'⟩⟩, p'⟩
        simp only [bitEncode_pair, List.length_append, length_delimit]
      have hA_len' : (bitEncode st.1.1.1).length ≤ 16 * N ^ 4 + 14 * N ^ 2 + N := by
        calc (bitEncode st.1.1.1).length ≤ N * (2 * (N * (2 * K + 1)) + 1) := hA_len
          _ = 16 * N ^ 4 + 14 * N ^ 2 + N := by dsimp only [K]; ring
      have hprev_len' : (bitEncode st.1.1.2).length ≤ 4 * N ^ 2 + 3 := by
        calc (bitEncode st.1.1.2).length ≤ K := hprev_len
          _ = 4 * N ^ 2 + 3 := by dsimp only [K]; ring
      omega
    simpa only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using hst_len
  have hfinal := isPolyTime_comp (isPolyTime_pair isPolyTime_id isPolyTime_id) hfold
  exact isPolyTime_ite (pt_snd (pt_snd (pt_fst hfinal)))
    (isPolyTime_const (0 : ℤ))
    (isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd (pt_fst hfinal))) (pt_snd (pt_fst (pt_fst hfinal))))
      isPolyTime_mulInt)

/- ### Polynomial-time rounding via threshold search, Gram basis selection, and Cramer's rule -/

private def listProd (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * x) 1

private lemma listProd_eq_prod (xs : List ℕ) : listProd xs = xs.prod := by
  unfold listProd
  suffices ∀ (l : List ℕ) (a : ℕ), l.foldl (· * ·) a = a * l.prod by simpa using this xs 1
  intro l; induction l with
  | nil => intro a; simp
  | cons x tl ih => intro a; simp [ih, mul_assoc]

private lemma pt_listProd : IsPolyTime listProd := by
  have hfold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (fun acc x => acc * x) 1) := by
    have hstep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 * q.2) :=
      isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_mulNat
    refine isPolyTime_foldlCtx (α := Bool) (β := ℕ) (γ := ℕ)
      (isPolyTime_const (1 : ℕ)) hstep (Polynomial.X + Polynomial.C 1) ?_
    intro b done rem
    have hval : done.foldl (fun acc x => acc * x) 1 = done.prod := listProd_eq_prod done
    rw [hval, bitEncode_nat_eq]
    have hprod_lt : ∀ l : List ℕ, l.prod < 2 ^ (1 + (l.map fun x => (bitEncode x).length).sum) := by
      intro l; induction l with
      | nil => simp
      | cons x tl ih =>
        simp only [List.prod_cons, List.map_cons, List.sum_cons]
        have hx := nat_lt_two_pow_bitEncode x
        calc x * tl.prod < 2 ^ (bitEncode x).length * 2 ^ (1 + (tl.map fun y => (bitEncode y).length).sum) :=
              Nat.mul_lt_mul'' hx ih
          _ = 2 ^ (1 + ((bitEncode x).length + (tl.map fun y => (bitEncode y).length).sum)) := by
              rw [← pow_add]; congr 1; omega
    have hsum1 := bitEncode_list_sum_le done
    have hsum2 : (bitEncode done).length ≤ (bitEncode (done ++ rem)).length := by
      rw [bitEncode_append, List.length_append]; omega
    have hsum3 : (bitEncode (done ++ rem)).length ≤ (bitEncode (b, done ++ rem)).length := by
      rw [bitEncode_pair, List.length_append]; omega
    have hlt := lt_of_lt_of_le (hprod_lt done)
      (Nat.pow_le_pow_right (by decide) (by omega : 1 + (done.map fun x => (bitEncode x).length).sum ≤
        (bitEncode (b, done ++ rem)).length + 1))
    have hlen := encodeNat_length_le_of_lt hlt
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hlen
  exact isPolyTime_comp (β := Bool × List ℕ) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hfold

private lemma pt_divIntIntRat : IsPolyTime (fun p : ℤ × ℤ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  have hc : IsPolyTime (fun p : ℤ × ℤ => decide (0 < (-p.2).toNat)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_comp isPolyTime_snd isPolyTime_intNegToNat))
      pt_ltNat
  have hden : IsPolyTime (fun p : ℤ × ℤ => p.2.natAbs) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_intNatAbs
  have ht : IsPolyTime (fun p : ℤ × ℤ => ((-p.1 : ℤ) : ℚ) / (p.2.natAbs : ℚ)) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_negInt) hden)
      isPolyTime_divIntRat
  have he : IsPolyTime (fun p : ℤ × ℤ => (p.1 : ℚ) / (p.2.natAbs : ℚ)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_fst hden) isPolyTime_divIntRat
  have h := isPolyTime_ite hc ht he
  have heq : (fun p : ℤ × ℤ => if decide (0 < (-p.2).toNat) then ((-p.1 : ℤ) : ℚ) / (p.2.natAbs : ℚ)
      else (p.1 : ℚ) / (p.2.natAbs : ℚ)) = (fun p : ℤ × ℤ => (p.1 : ℚ) / (p.2 : ℚ)) := by
    funext ⟨a, b⟩
    by_cases hb : b < 0
    · have h1 : 0 < (-b).toNat := by omega
      have hb_abs : ((b.natAbs : ℕ) : ℚ) = -(b : ℚ) := by
        have h : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb.le
        rw [← Int.cast_natCast, h, Int.cast_neg]
      simp [h1, hb_abs]
    · have h1 : ¬(0 < (-b).toNat) := by omega
      have hb_abs : ((b.natAbs : ℕ) : ℚ) = (b : ℚ) := by
        have h : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (by omega)
        rw [← Int.cast_natCast, h]
      simp [h1, hb_abs]
  exact heq ▸ h

private def yDen (d : List Bool) (y : List ℚ) : ℕ :=
  listProd ((List.range d.length).map fun j => (y[j]?.getD 0).den)

private lemma listProd_range_eq_fin_prod (n : ℕ) (f : ℕ → ℕ) :
    listProd ((List.range n).map f) = ∏ j : Fin n, f j.val := by
  rw [listProd_eq_prod]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ih, Fin.prod_univ_castSucc]
    rfl

private lemma listProd_map_eq_fin_prod {α : Type*} (l : List α) (f : α → ℕ) :
    listProd (l.map f) = ∏ i : Fin l.length, f (l.get i) := by
  rw [listProd_eq_prod]
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem]
    rw [ih]
    rfl

private lemma yDen_pos (d : List Bool) (y : List ℚ) : 0 < yDen d y := by
  unfold yDen
  rw [listProd_range_eq_fin_prod]
  exact Finset.prod_pos fun j _ => (y[j.val]?.getD 0).den_pos

private lemma yDen_dvd (d : List Bool) (y : List ℚ) (j : Fin d.length) :
    (y[j.val]?.getD 0).den ∣ yDen d y := by
  unfold yDen
  rw [listProd_range_eq_fin_prod]
  exact Finset.dvd_prod_of_mem (fun k : Fin d.length => (y[k.val]?.getD 0).den) (Finset.mem_univ j)

private lemma pt_yDen : IsPolyTime (fun p : List Bool × List ℚ => yDen p.1 p.2) := by
  have hidx : IsPolyTime (fun p : List Bool × List ℚ => List.range p.1.length) :=
    isPolyTime_comp (β := List Bool) isPolyTime_fst isPolyTime_listIndices
  have hentry : IsPolyTime (fun q : (List Bool × List ℚ) × ℕ => (q.1.2[q.2]?.getD 0).den) :=
    isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_listGetD (0 : ℚ)))
      isPolyTime_ratDen
  exact isPolyTime_comp (isPolyTime_mapCtx hidx hentry) pt_listProd

private def rowDen (d : List Bool) (r : Row) : ℕ :=
  r.2.den * listProd ((List.range d.length).map fun j => (r.1[j]?.getD 0).den)

private def commonDenAlgo (z : Input) : ℕ :=
  listProd (z.2.map fun r => rowDen z.1 r)

private lemma commonDenAlgo_eq (z : Input) : commonDenAlgo z = commonDen z := by
  unfold commonDenAlgo commonDen
  rw [listProd_map_eq_fin_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  unfold rowDen
  rw [listProd_range_eq_fin_prod]
  rfl

private lemma pt_commonDenAlgo : IsPolyTime commonDenAlgo := by
  have hrow : IsPolyTime (fun p : Input × Row => rowDen p.1.1 p.2) := by
    have hidx : IsPolyTime (fun p : Input × Row => List.range p.1.1.length) :=
      isPolyTime_comp (β := List Bool) (pt_fst isPolyTime_fst) isPolyTime_listIndices
    have hdenj : IsPolyTime (fun q : (Input × Row) × ℕ => (q.1.2.1[q.2]?.getD 0).den) :=
      isPolyTime_comp
        (isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd isPolyTime_fst)) isPolyTime_snd)
          (isPolyTime_listGetD (0 : ℚ)))
        isPolyTime_ratDen
    have hprod := isPolyTime_comp (isPolyTime_mapCtx hidx hdenj) pt_listProd
    have hrhs : IsPolyTime (fun p : Input × Row => p.2.2.den) :=
      isPolyTime_comp (pt_snd (isPolyTime_snd (α := Input) (β := Row))) isPolyTime_ratDen
    exact isPolyTime_comp (isPolyTime_pair hrhs hprod) isPolyTime_mulNat
  exact isPolyTime_comp (β := List ℕ) (isPolyTime_mapCtx isPolyTime_snd hrow) pt_listProd

private def scaleRat (D : ℕ) (q : ℚ) : ℤ :=
  (↑(D / q.den) : ℤ) * q.num

private lemma scaleRat_cast (D : ℕ) (q : ℚ) (hd : q.den ∣ D) :
    (scaleRat D q : ℚ) = (D : ℚ) * q := by
  have h := Nat.div_mul_cancel hd
  have hQ : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by exact_mod_cast h
  have hden : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  simp only [scaleRat, Int.cast_mul, Int.cast_natCast]
  rw [← hQ, mul_assoc]
  congr 1
  have hnum := (div_eq_iff (ne_of_gt hden)).mp (Rat.num_div_den q)
  rw [hnum, mul_comm]

private lemma pt_scaleRat : IsPolyTime (fun p : ℕ × ℚ => scaleRat p.1 p.2) := by
  have hdiv : IsPolyTime (fun p : ℕ × ℚ => (↑(p.1 / p.2.den) : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hnum : IsPolyTime (fun p : ℕ × ℚ => p.2.num) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_ratNum
  exact isPolyTime_comp (isPolyTime_pair hdiv hnum) isPolyTime_mulInt

private def intRows (z : Input) : List (List ℤ × ℤ) :=
  let D := commonDenAlgo z
  z.2.map fun r => ((List.range z.1.length).map fun j => scaleRat D (r.1[j]?.getD 0), scaleRat D r.2)

private lemma intRows_length (z : Input) : (intRows z).length = z.2.length := by
  simp [intRows]

private lemma intRows_get (z : Input) (i : Fin z.2.length) :
    ((intRows z)[i.val]?.getD ([], 0)).1.length = z.1.length ∧
    (∀ j : Fin z.1.length, ((intRows z)[i.val]?.getD ([], 0)).1[j.val]?.getD 0 = coeffMatrix z i j) ∧
    ((intRows z)[i.val]?.getD ([], 0)).2 = coeffRhs z i := by
  simp only [intRows, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
    Option.getD_some, List.length_map, List.length_range, true_and]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
      scaleRat, commonDenAlgo_eq, coeffMatrix, integralEntry, coefficients, Fin.cases_succ,
      List.get_eq_getElem]
  · simp only [scaleRat, commonDenAlgo_eq, coeffRhs, integralEntry, coefficients, Fin.cases_zero,
      List.get_eq_getElem]

private lemma pt_intRows : IsPolyTime intRows := by
  have hpack : IsPolyTime (fun z : Input => (z, commonDenAlgo z)) :=
    isPolyTime_pair isPolyTime_id pt_commonDenAlgo
  have hrow : IsPolyTime (fun q : (Input × ℕ) × Row =>
      ((List.range q.1.1.1.length).map fun j => scaleRat q.1.2 (q.2.1[j]?.getD 0),
        scaleRat q.1.2 q.2.2)) := by
    have hidx : IsPolyTime (fun q : (Input × ℕ) × Row => List.range q.1.1.1.length) :=
      isPolyTime_comp (β := List Bool) (pt_fst (pt_fst isPolyTime_fst)) isPolyTime_listIndices
    have hentry : IsPolyTime (fun r : ((Input × ℕ) × Row) × ℕ =>
        scaleRat r.1.1.2 (r.1.2.1[r.2]?.getD 0)) :=
      isPolyTime_comp
        (isPolyTime_pair (pt_snd (pt_fst isPolyTime_fst))
          (isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd isPolyTime_fst)) isPolyTime_snd)
            (isPolyTime_listGetD (0 : ℚ))))
        pt_scaleRat
    have hrhs : IsPolyTime (fun q : (Input × ℕ) × Row => scaleRat q.1.2 q.2.2) :=
      isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) (pt_snd isPolyTime_snd)) pt_scaleRat
    exact isPolyTime_pair (isPolyTime_mapCtx hidx hentry) hrhs
  exact isPolyTime_comp (β := Input × ℕ) hpack (isPolyTime_mapCtx (pt_snd isPolyTime_fst) hrow)

private def yInt (d : List Bool) (y : List ℚ) : List ℤ :=
  let Dy := yDen d y
  (List.range d.length).map fun j => scaleRat Dy (y[j]?.getD 0)

private lemma yInt_cast (d : List Bool) (y : List ℚ) (j : Fin d.length) :
    ((yInt d y)[j.val]?.getD 0 : ℚ) = (yDen d y : ℚ) * y[j.val]?.getD 0 := by
  simp only [yInt, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  exact scaleRat_cast (yDen d y) (y[j.val]?.getD 0) (yDen_dvd d y j)

private lemma pt_yInt : IsPolyTime (fun p : List Bool × List ℚ => yInt p.1 p.2) := by
  have hpack : IsPolyTime (fun p : List Bool × List ℚ => (p, yDen p.1 p.2)) :=
    isPolyTime_pair isPolyTime_id pt_yDen
  have hidx : IsPolyTime (fun q : (List Bool × List ℚ) × ℕ => List.range q.1.1.length) :=
    isPolyTime_comp (β := List Bool) (pt_fst isPolyTime_fst) isPolyTime_listIndices
  have hentry : IsPolyTime (fun r : ((List Bool × List ℚ) × ℕ) × ℕ =>
      scaleRat r.1.2 (r.1.1.2[r.2]?.getD 0)) :=
    isPolyTime_comp
      (isPolyTime_pair (pt_snd isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_pair (pt_snd (pt_fst isPolyTime_fst)) isPolyTime_snd)
          (isPolyTime_listGetD (0 : ℚ))))
      pt_scaleRat
  exact isPolyTime_comp hpack (isPolyTime_mapCtx hidx hentry)

private def pow8Nat (n : ℕ) : ℕ :=
  let a := n * n
  let b := a * a
  b * b

private lemma pt_pow8Nat : IsPolyTime pow8Nat := by
  have hsq : IsPolyTime (fun n : ℕ => n * n) :=
    isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair isPolyTime_id isPolyTime_id) isPolyTime_mulNat
  have h4 : IsPolyTime (fun n : ℕ => (n * n) * (n * n)) := isPolyTime_comp (β := ℕ) hsq hsq
  have h8 : IsPolyTime (fun n : ℕ => ((n * n) * (n * n)) * ((n * n) * (n * n))) :=
    isPolyTime_comp (β := ℕ) h4 hsq
  exact h8

private def mag7 (z : Input) : ℕ := 2 ^ (size z ^ 7)

private lemma pt_mag7 : IsPolyTime mag7 := by
  change IsPolyTime (fun z : Input => 2 ^ (((bitEncode z).length + 1) ^ 7))
  exact isPolyTime_pow2BitLenPow (α := Input) 6

private lemma pt_mag6 : IsPolyTime magnitude := by
  change IsPolyTime (fun z : Input => 2 ^ (((bitEncode z).length + 1) ^ 6))
  exact isPolyTime_pow2BitLenPow (α := Input) 5

private def gainNat (z : Input) : ℕ :=
  pow8Nat (mag7 z) * pow8Nat (magnitude z)

private lemma gainNat_cast (z : Input) : (gainNat z : ℚ) = gain z := by
  have hnat : gainNat z = magnitude z ^ (8 * size z + 8) := by
    dsimp only [gainNat, pow8Nat, mag7, magnitude]
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [hnat, gain, Nat.cast_pow]

private lemma pt_mulNat_comp {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x * g x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair hf hg) isPolyTime_mulNat

private lemma pt_gainNat : IsPolyTime gainNat :=
  pt_mulNat_comp (isPolyTime_comp (β := ℕ) pt_mag7 pt_pow8Nat)
    (isPolyTime_comp (β := ℕ) pt_mag6 pt_pow8Nat)

private def testThresh (scaledRes : List ℕ) (K cur : ℕ) : Bool :=
  scaledRes.foldl (fun acc r => acc && (!decide (cur < r) || decide (cur * K < r))) true

private lemma testThresh_eq_all (scaledRes : List ℕ) (K cur : ℕ) :
    testThresh scaledRes K cur = scaledRes.all fun r => !decide (cur < r) || decide (cur * K < r) := by
  unfold testThresh
  suffices ∀ (l : List ℕ) (b : Bool),
      l.foldl (fun acc r => acc && (!decide (cur < r) || decide (cur * K < r))) b =
        (b && l.all fun r => !decide (cur < r) || decide (cur * K < r)) by
    simpa using this scaledRes true
  intro l; induction l with
  | nil => intro b; simp
  | cons r tl ih => intro b; simp [ih, Bool.and_assoc]

private lemma pt_testThresh :
    IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => testThresh p.2 p.1.1 p.1.2) := by
  have hstep : IsPolyTime (fun q : ((ℕ × ℕ) × Bool) × ℕ =>
      q.1.2 && (!decide (q.1.1.2 < q.2) || decide (q.1.1.2 * q.1.1.1 < q.2))) := by
    have hq : IsPolyTime (id : (((ℕ × ℕ) × Bool) × ℕ) → _) := isPolyTime_id
    have hK := pt_fst (pt_fst (pt_fst hq))
    have hcur := pt_snd (pt_fst (pt_fst hq))
    have hacc := pt_snd (pt_fst hq)
    have hr := pt_snd hq
    have hc1 := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair hcur hr) pt_ltNat) pt_not
    have hc2 := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (isPolyTime_pair hcur hK) isPolyTime_mulNat) hr)
      pt_ltNat
    exact isPolyTime_comp (isPolyTime_pair hacc (isPolyTime_comp (isPolyTime_pair hc1 hc2) pt_or)) isPolyTime_and
  refine isPolyTime_foldlCtx (isPolyTime_const true) hstep (Polynomial.C 1) ?_
  intro _ done rem
  simp only [Polynomial.eval_C]
  cases done.foldl _ true <;> decide

private def findThreshStep (ctx : (List ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  if st.2 then st
  else if testThresh ctx.1.1 ctx.1.2 st.1.1 then ((st.1.1, st.1.1), true)
  else ((st.1.1 * ctx.1.2, st.1.2), false)

private def findThreshNat (scaledRes : List ℕ) (K base : ℕ) (steps : List Row) : ℕ :=
  let finalSt := steps.foldl (fun st _ => findThreshStep ((scaledRes, K), base) st) ((base, base), false)
  finalSt.1.2

private lemma pt_findThreshNat :
    IsPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × List Row =>
      findThreshNat p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hinit : IsPolyTime (fun ctx : (List ℕ × ℕ) × ℕ => ((ctx.2, ctx.2), false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_snd isPolyTime_snd) (isPolyTime_const false)
  have hstep : IsPolyTime (fun q : (((List ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Bool)) × Row =>
      findThreshStep q.1.1 q.1.2) := by
    have hctx : IsPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Bool) => findThreshStep x.1 x.2) := by
      have hx : IsPolyTime (id : (((List ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Bool)) → _) := isPolyTime_id
      have hsr := pt_fst (pt_fst (pt_fst hx))
      have hK := pt_snd (pt_fst (pt_fst hx))
      have hcur := pt_fst (pt_fst (pt_snd hx))
      have hbest := pt_snd (pt_fst (pt_snd hx))
      have hfound := pt_snd (pt_snd hx)
      have htest := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hK hcur) hsr) pt_testThresh
      have hyes := isPolyTime_pair (isPolyTime_pair hcur hcur) (isPolyTime_const true)
      have hno := isPolyTime_pair
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_pair hcur hK) isPolyTime_mulNat) hbest)
        (isPolyTime_const false)
      exact isPolyTime_ite hfound isPolyTime_snd (isPolyTime_ite htest hyes hno)
    exact isPolyTime_comp isPolyTime_fst hctx
  have hfold : IsPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × List Row =>
      p.2.foldl (fun st _ => findThreshStep p.1 st) ((p.1.2, p.1.2), false)) := by
    refine isPolyTime_foldlCtx hinit hstep
      (Polynomial.C 16 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 16) ?_
    intro ⟨⟨sr, K⟩, base⟩ done rem
    let N := (bitEncode (((sr, K), base), done ++ rem)).length
    have hK_lt : K < 2 ^ N := by
      have h1 : (bitEncode K).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      exact lt_of_lt_of_le (nat_lt_two_pow_bitEncode K) (Nat.pow_le_pow_right (by decide) h1)
    have hbase_lt : base < 2 ^ N := by
      have h1 : (bitEncode base).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      exact lt_of_lt_of_le (nat_lt_two_pow_bitEncode base) (Nat.pow_le_pow_right (by decide) h1)
    have hdone_le : done.length ≤ N := by
      have h1 : done.length ≤ (done ++ rem).length := by simp
      have h2 := list_length_le_bitEncode_length (done ++ rem)
      have h3 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hbd : ∀ l : List Row,
        let st := l.foldl (fun s _ => findThreshStep ((sr, K), base) s) ((base, base), false)
        st.1.1 < 2 ^ (N + N * l.length) ∧ st.1.2 < 2 ^ (N + N * l.length) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp [hbase_lt]
      | append_singleton xs x ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
        set st := xs.foldl (fun s _ => findThreshStep ((sr, K), base) s) ((base, base), false)
        obtain ⟨h1, h2⟩ := ih
        have hmono : N + N * xs.length ≤ N + N * (xs.length + 1) := by nlinarith
        unfold findThreshStep
        split_ifs
        · exact ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hmono),
                 lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hmono)⟩
        · exact ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hmono),
                 lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hmono)⟩
        · refine ⟨?_, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hmono)⟩
          calc st.1.1 * K < 2 ^ (N + N * xs.length) * 2 ^ N := Nat.mul_lt_mul'' h1 hK_lt
            _ = 2 ^ (N + N * (xs.length + 1)) := by rw [← pow_add]; congr 1; ring
    set st := done.foldl (fun s _ => findThreshStep ((sr, K), base) s) ((base, base), false)
    obtain ⟨h1, h2⟩ := hbd done
    have hexp : N + N * done.length ≤ N + N * N := Nat.add_le_add_left (Nat.mul_le_mul_left N hdone_le) N
    have hl1 : (bitEncode st.1.1).length ≤ N + N * N := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hexp))
    have hl2 : (bitEncode st.1.2).length ≤ N + N * N := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hexp))
    have hl3 : (bitEncode st.2).length ≤ 1 := by cases st.2 <;> decide
    have hst_len : (bitEncode st).length ≤ 16 * N ^ 2 + 16 * N + 16 := by
      have hlen : (bitEncode st).length =
          2 * (2 * (bitEncode st.1.1).length + 1 + (bitEncode st.1.2).length) + 1 +
          (bitEncode st.2).length := by
        rcases st with ⟨⟨a1, a2⟩, b⟩
        simp only [bitEncode_pair, List.length_append, length_delimit]
      have hsq : N * N = N ^ 2 := (pow_two N).symm
      omega
    simpa only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using hst_len
  exact pt_snd (pt_fst hfold)

private def thresholdNat (zy : Input × List ℚ) : ℕ :=
  let z := zy.1
  let y := zy.2
  let Dy := yDen z.1 y
  let yI := yInt z.1 y
  let P := precisionDen z
  let K := gainNat z
  let D := commonDenAlgo z
  let scaledRes := (intRows z).map fun row => (intDot row.1 yI - (Dy : ℤ) * row.2).natAbs * P
  findThreshNat scaledRes K (Dy * D) (z.2 ++ [([], 0)])

private lemma pt_thresholdNat : IsPolyTime thresholdNat := by
  have hDy : IsPolyTime (fun zy : Input × List ℚ => yDen zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yDen
  have hyI : IsPolyTime (fun zy : Input × List ℚ => yInt zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yInt
  have hP : IsPolyTime (fun zy : Input × List ℚ => precisionDen zy.1) :=
    isPolyTime_comp isPolyTime_fst (isPolyTime_pow2BitLenPow (α := Input) 13)
  have hK : IsPolyTime (fun zy : Input × List ℚ => gainNat zy.1) :=
    isPolyTime_comp isPolyTime_fst pt_gainNat
  have hD : IsPolyTime (fun zy : Input × List ℚ => commonDenAlgo zy.1) :=
    isPolyTime_comp isPolyTime_fst pt_commonDenAlgo
  have hrows : IsPolyTime (fun zy : Input × List ℚ => intRows zy.1) :=
    isPolyTime_comp isPolyTime_fst pt_intRows
  have hscaledRes : IsPolyTime (fun zy : Input × List ℚ =>
      (intRows zy.1).map fun row =>
        (intDot row.1 (yInt zy.1.1 zy.2) - (yDen zy.1.1 zy.2 : ℤ) * row.2).natAbs * precisionDen zy.1) := by
    have hpack : IsPolyTime (fun zy : Input × List ℚ => ((yDen zy.1.1 zy.2, yInt zy.1.1 zy.2), precisionDen zy.1)) :=
      isPolyTime_pair (isPolyTime_pair hDy hyI) hP
    have hstep : IsPolyTime (fun q : ((ℕ × List ℤ) × ℕ) × (List ℤ × ℤ) =>
        (intDot q.2.1 q.1.1.2 - (q.1.1.1 : ℤ) * q.2.2).natAbs * q.1.2) := by
      have hq : IsPolyTime (id : (((ℕ × List ℤ) × ℕ) × (List ℤ × ℤ)) → _) := isPolyTime_id
      have hdot := isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd hq)) (pt_snd (pt_fst (pt_fst hq))))
        pt_intDot
      have hDyZ := isPolyTime_comp (pt_fst (pt_fst (pt_fst hq))) isPolyTime_natToInt
      have hmul := isPolyTime_comp (isPolyTime_pair hDyZ (pt_snd (pt_snd hq))) isPolyTime_mulInt
      have hsub := isPolyTime_comp (isPolyTime_pair hdot hmul) isPolyTime_subInt
      have habs := isPolyTime_comp hsub isPolyTime_intNatAbs
      exact isPolyTime_comp (isPolyTime_pair habs (pt_snd (pt_fst hq))) isPolyTime_mulNat
    exact isPolyTime_comp (isPolyTime_pair hpack hrows) (isPolyTime_mapCtx isPolyTime_snd
      (isPolyTime_comp (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) hstep))
  have hbase := isPolyTime_comp (isPolyTime_pair hDy hD) isPolyTime_mulNat
  have hsteps : IsPolyTime (fun zy : Input × List ℚ => zy.1.2 ++ [([], (0 : ℚ))]) :=
    isPolyTime_comp (isPolyTime_pair (pt_snd isPolyTime_fst) (isPolyTime_const [([], (0 : ℚ))]))
      isPolyTime_append
  exact isPolyTime_comp (β := ((List ℕ × ℕ) × ℕ) × List Row)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hscaledRes hK) hbase) hsteps)
    pt_findThreshNat

private lemma intRow_res_cast (z : Input) (y : List ℚ) (i : Fin z.2.length) :
    let row := (intRows z)[i.val]?.getD ([], 0)
    ((intDot row.1 (yInt z.1 y) - (yDen z.1 y : ℤ) * row.2 : ℤ) : ℚ) =
      (yDen z.1 y : ℚ) * residual z y i := by
  intro row
  obtain ⟨hlen, ha, hb⟩ := intRows_get z i
  change ((intDot row.1 (yInt z.1 y) - (yDen z.1 y : ℤ) * row.2 : ℤ) : ℚ) = _
  rw [intDot_eq_sum row.1 (yInt z.1 y) hlen, hb]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, residual, Matrix.mulVec,
    dotProduct, castMatrix, Matrix.map_apply, Int.coe_castRingHom, coordinateVector]
  have hsum : (∑ j : Fin z.1.length, (row.1[j.val]?.getD 0 : ℚ) * ((yInt z.1 y)[j.val]?.getD 0 : ℚ)) =
      (yDen z.1 y : ℚ) * ∑ j : Fin z.1.length, (coeffMatrix z i j : ℚ) * y[j.val]?.getD 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha j, yInt_cast z.1 y j]
    ring
  rw [hsum]
  ring

private lemma intRow_res_natAbs_cast (z : Input) (y : List ℚ) (i : Fin z.2.length) :
    let row := (intRows z)[i.val]?.getD ([], 0)
    ((intDot row.1 (yInt z.1 y) - (yDen z.1 y : ℤ) * row.2).natAbs : ℚ) =
      (yDen z.1 y : ℚ) * |residual z y i| := by
  intro row
  rw [← natAbs_cast_rat, intRow_res_cast z y i, abs_mul, abs_of_pos (by exact_mod_cast yDen_pos z.1 y)]

private lemma findThreshNat_spec (sr : List ℕ) (K base : ℕ) (steps : List Row) :
    ∀ k : ℕ, k ≤ steps.length →
      let st := (steps.take k).foldl (fun s _ => findThreshStep ((sr, K), base) s) ((base, base), false)
      match (List.range k).find? (fun j => testThresh sr K (base * K ^ j)) with
      | some j => st.2 = true ∧ st.1.2 = base * K ^ j
      | none => st.2 = false ∧ st.1.1 = base * K ^ k ∧ st.1.2 = base := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ steps.length := by omega
    have htake : steps.take (k + 1) = steps.take k ++ [steps[k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < steps.length), Option.toList_some]
    dsimp only
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, List.range_succ, List.find?_append]
    have hih := ih hk'
    set st := (steps.take k).foldl (fun s _ => findThreshStep ((sr, K), base) s) ((base, base), false)
    cases hf : (List.range k).find? (fun j => testThresh sr K (base * K ^ j)) with
    | some j =>
      rw [hf] at hih
      simp only [Option.some_or, findThreshStep, hih.1, ↓reduceIte, hih.2, and_self]
    | none =>
      rw [hf] at hih
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      unfold findThreshStep
      rw [hih.1]
      simp only [Bool.false_eq_true, ↓reduceIte, hih.2.1, hih.2.2]
      cases ht : testThresh sr K (base * K ^ k)
      · simp only [Bool.false_eq_true, ↓reduceIte, true_and, and_true]
        rw [pow_succ, mul_assoc]
      · simp

private lemma thresholdNat_cast (z : Input) (y : List ℚ) :
    (thresholdNat (z, y) : ℚ) = (yDen z.1 y : ℚ) * (precisionDen z : ℚ) * roundingThreshold z y := by
  let Dy := yDen z.1 y
  let P := precisionDen z
  let K := gainNat z
  let D := commonDenAlgo z
  let sr := (intRows z).map fun row => (intDot row.1 (yInt z.1 y) - (Dy : ℤ) * row.2).natAbs * P
  have hDy : (0 : ℚ) < (Dy : ℚ) := by exact_mod_cast yDen_pos z.1 y
  have hP : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
  have htest_eq (j : ℕ) :
      testThresh sr K (Dy * D * K ^ j) = exponentTest (fun i => |residual z y i|) (scaledPrecision z) (gain z) j := by
    rw [testThresh_eq_all]
    dsimp only [sr]
    apply Bool.eq_iff_iff.mpr
    simp only [exponentTest, List.all_eq_true, List.mem_map, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro h i hlt
      have hmem : (intRows z)[i.val]?.getD ([], 0) ∈ intRows z := by
        rw [List.getElem?_eq_getElem (by rw [intRows_length]; exact i.isLt), Option.getD_some]
        exact List.getElem_mem _
      have hi := h _ ⟨_, hmem, rfl⟩
      have h1 : (Dy * D * K ^ j : ℚ) <
          ((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
            (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P : ℚ) := by
        rw [intRow_res_natAbs_cast z y i, show (D : ℚ) = (commonDen z : ℚ) by exact_mod_cast commonDenAlgo_eq z,
          show (K : ℚ) = gain z from gainNat_cast z]
        unfold scaledPrecision precision at hlt
        have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hDy hP)
        have hne : (precisionDen z : ℚ) ≠ 0 := ne_of_gt hP
        have hlhs : (Dy : ℚ) * (P : ℚ) * (1 / (precisionDen z : ℚ) * (commonDen z : ℚ) * gain z ^ j) =
            (Dy : ℚ) * (commonDen z : ℚ) * gain z ^ j := by
          dsimp only [P]; field_simp [hne]
        have hrhs : (Dy : ℚ) * (P : ℚ) * |residual z y i| = (Dy : ℚ) * |residual z y i| * (P : ℚ) := by ring
        rw [hlhs, hrhs] at hmul
        exact hmul
      have h1' : Dy * D * K ^ j <
          (intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
            (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P := by
        exact_mod_cast h1
      rcases hi with hnot | h2
      · exact (hnot h1').elim
      · have h2Q : ((Dy * D * K ^ j * K : ℕ) : ℚ) <
            (((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
              (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P : ℕ) : ℚ) := by
          exact_mod_cast h2
        have hres_abs : ((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
            (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs : ℚ) =
            (Dy : ℚ) * |residual z y i| := intRow_res_natAbs_cast z y i
        simp only [Nat.cast_mul, Nat.cast_pow, hres_abs,
          show (D : ℚ) = (commonDen z : ℚ) by exact_mod_cast commonDenAlgo_eq z,
          show (K : ℚ) = gain z from gainNat_cast z] at h2Q
        unfold scaledPrecision precision
        have hne : (P : ℚ) ≠ 0 := ne_of_gt hP
        have hswap : (Dy : ℚ) * |residual z y i| * (P : ℚ) = (Dy : ℚ) * (P : ℚ) * |residual z y i| := by ring
        have hmul : (Dy : ℚ) * (P : ℚ) * (gain z * (1 / (P : ℚ) * (commonDen z : ℚ) * gain z ^ j)) <
            (Dy : ℚ) * (P : ℚ) * |residual z y i| := by
          have hl : (Dy : ℚ) * (P : ℚ) * (gain z * (1 / (P : ℚ) * (commonDen z : ℚ) * gain z ^ j)) =
              (Dy : ℚ) * (commonDen z : ℚ) * gain z ^ j * gain z := by field_simp [hne]
          rw [hl]
          linarith [hswap]
        exact lt_of_mul_lt_mul_left hmul (mul_pos hDy hP).le
    · intro h r ⟨row, hrow, hr⟩
      subst hr
      obtain ⟨idx, hidx_lt, hrow_eq⟩ := List.getElem_of_mem hrow
      have hi_lt : idx < z.2.length := by rw [intRows_length] at hidx_lt; exact hidx_lt
      let i : Fin z.2.length := ⟨idx, hi_lt⟩
      have hrow_i : (intRows z)[i.val]?.getD ([], 0) = row := by
        rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some, hrow_eq]
      rw [← hrow_i]
      by_cases hlt : Dy * D * K ^ j <
          (intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
            (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P
      · right
        have hres_abs : ((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
            (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs : ℚ) =
            (Dy : ℚ) * |residual z y i| := intRow_res_natAbs_cast z y i
        have hltQ : ((Dy * D * K ^ j : ℕ) : ℚ) <
            (((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
              (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P : ℕ) : ℚ) := by
          exact_mod_cast hlt
        simp only [Nat.cast_mul, Nat.cast_pow, hres_abs,
          show (D : ℚ) = (commonDen z : ℚ) by exact_mod_cast commonDenAlgo_eq z,
          show (K : ℚ) = gain z from gainNat_cast z] at hltQ
        have hswap : (Dy : ℚ) * |residual z y i| * (P : ℚ) = (Dy : ℚ) * (P : ℚ) * |residual z y i| := by ring
        have hlt' : scaledPrecision z * gain z ^ j < |residual z y i| := by
          unfold scaledPrecision precision
          have hne : (P : ℚ) ≠ 0 := ne_of_gt hP
          have hmul : (Dy : ℚ) * (P : ℚ) * (1 / (P : ℚ) * (commonDen z : ℚ) * gain z ^ j) <
              (Dy : ℚ) * (P : ℚ) * |residual z y i| := by
            have hl : (Dy : ℚ) * (P : ℚ) * (1 / (P : ℚ) * (commonDen z : ℚ) * gain z ^ j) =
                (Dy : ℚ) * (commonDen z : ℚ) * gain z ^ j := by field_simp [hne]
            rw [hl]
            linarith [hswap]
          exact lt_of_mul_lt_mul_left hmul (mul_pos hDy hP).le
        have hres := h i hlt'
        unfold scaledPrecision precision at hres
        have hmul := mul_lt_mul_of_pos_left hres (mul_pos hDy hP)
        have hne : (P : ℚ) ≠ 0 := ne_of_gt hP
        have hl : (Dy : ℚ) * (P : ℚ) * (gain z * (1 / (P : ℚ) * (commonDen z : ℚ) * gain z ^ j)) =
            (Dy : ℚ) * (commonDen z : ℚ) * gain z ^ j * gain z := by field_simp [hne]
        rw [hl] at hmul
        have hresQ : ((Dy * D * K ^ j * K : ℕ) : ℚ) <
            (((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
              (Dy : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * P : ℕ) : ℚ) := by
          simp only [Nat.cast_mul, Nat.cast_pow, hres_abs,
            show (D : ℚ) = (commonDen z : ℚ) by exact_mod_cast commonDenAlgo_eq z,
            show (K : ℚ) = gain z from gainNat_cast z]
          linarith [hswap]
        exact_mod_cast hresQ
      · exact Or.inl hlt
  have hsteps_len : (z.2 ++ [([], (0 : ℚ))]).length = z.2.length + 1 := by simp
  have hspec := findThreshNat_spec sr K (Dy * D) (z.2 ++ [([], 0)]) (z.2.length + 1) (by omega)
  have htake_all : (z.2 ++ [([], (0 : ℚ))]).take (z.2.length + 1) = z.2 ++ [([], 0)] := by
    rw [List.take_of_length_le (by omega)]
  rw [htake_all] at hspec
  have hfind_eq : (List.range (z.2.length + 1)).find? (fun j => testThresh sr K (Dy * D * K ^ j)) =
      (List.range (z.2.length + 1)).find? (exponentTest (fun i => |residual z y i|) (scaledPrecision z) (gain z)) :=
    congrArg (fun f => (List.range (z.2.length + 1)).find? f) (funext htest_eq)
  rw [hfind_eq] at hspec
  unfold thresholdNat findThreshNat roundingThreshold threshold
  dsimp only [Dy, P, K, D, sr] at hspec ⊢
  cases hf : (List.range (z.2.length + 1)).find?
      (exponentTest (fun i => |residual z y i|) (scaledPrecision z) (gain z)) with
  | none =>
    obtain ⟨j, hj⟩ := exists_admissibleExponent (fun i => |residual z y i|)
      (scaledPrecision z) (gain z) (scaledPrecision_pos z).le (gain_ge_one z)
    have htestj : exponentTest (fun i => |residual z y i|) (scaledPrecision z) (gain z) j = true := by
      simp only [exponentTest, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
      exact hj.2
    exact ((List.find?_eq_none.mp hf) j (List.mem_range.mpr (Nat.lt_succ_of_le hj.1)) htestj).elim
  | some j =>
    rw [hf] at hspec
    rw [hspec.2, Option.getD_some]
    simp only [Nat.cast_mul, Nat.cast_pow, commonDenAlgo_eq, gainNat_cast, scaledPrecision, precision]
    have hne : (precisionDen z : ℚ) ≠ 0 := ne_of_gt hP
    calc (yDen z.1 y : ℚ) * (commonDen z : ℚ) * gain z ^ j
        = (yDen z.1 y : ℚ) * ((precisionDen z : ℚ) * (precisionDen z : ℚ)⁻¹) *
            (commonDen z : ℚ) * gain z ^ j := by rw [mul_inv_cancel₀ hne, mul_one]
      _ = (yDen z.1 y : ℚ) * (precisionDen z : ℚ) *
            (1 / (precisionDen z : ℚ) * (commonDen z : ℚ) * gain z ^ j) := by rw [one_div]; ring

private def nearIntRows (zy : Input × List ℚ) : List (List ℤ × ℤ) :=
  let Dy := yDen zy.1.1 zy.2
  let yI := yInt zy.1.1 zy.2
  let P := precisionDen zy.1
  let T := thresholdNat zy
  (intRows zy.1).filter fun row => decide ((intDot row.1 yI - (Dy : ℤ) * row.2).natAbs * P ≤ T)

private lemma pt_nearIntRows : IsPolyTime nearIntRows := by
  have hDy : IsPolyTime (fun zy : Input × List ℚ => yDen zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yDen
  have hyI : IsPolyTime (fun zy : Input × List ℚ => yInt zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yInt
  have hP : IsPolyTime (fun zy : Input × List ℚ => precisionDen zy.1) :=
    isPolyTime_comp isPolyTime_fst (isPolyTime_pow2BitLenPow (α := Input) 13)
  have hT : IsPolyTime thresholdNat := pt_thresholdNat
  have hrows : IsPolyTime (fun zy : Input × List ℚ => intRows zy.1) :=
    isPolyTime_comp isPolyTime_fst pt_intRows
  have hpack : IsPolyTime (fun zy : Input × List ℚ =>
      (((yDen zy.1.1 zy.2, yInt zy.1.1 zy.2), (precisionDen zy.1, thresholdNat zy)), intRows zy.1)) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hDy hyI) (isPolyTime_pair hP hT)) hrows
  have hpred : IsPolyTime (fun q : (((ℕ × List ℤ) × (ℕ × ℕ)) × List (List ℤ × ℤ)) × (List ℤ × ℤ) =>
      decide ((intDot q.2.1 q.1.1.1.2 - (q.1.1.1.1 : ℤ) * q.2.2).natAbs * q.1.1.2.1 ≤ q.1.1.2.2)) := by
    have hq : IsPolyTime (id : ((((ℕ × List ℤ) × (ℕ × ℕ)) × List (List ℤ × ℤ)) × (List ℤ × ℤ)) → _) :=
      isPolyTime_id
    have hdot := isPolyTime_comp
      (isPolyTime_pair (pt_fst (pt_snd hq)) (pt_snd (pt_fst (pt_fst (pt_fst hq))))) pt_intDot
    have hDyZ := isPolyTime_comp (pt_fst (pt_fst (pt_fst (pt_fst hq)))) isPolyTime_natToInt
    have hmul := isPolyTime_comp (isPolyTime_pair hDyZ (pt_snd (pt_snd hq))) isPolyTime_mulInt
    have hsub := isPolyTime_comp (isPolyTime_pair hdot hmul) isPolyTime_subInt
    have habs := isPolyTime_comp hsub isPolyTime_intNatAbs
    have hscaled := isPolyTime_comp (isPolyTime_pair habs (pt_fst (pt_snd (pt_fst (pt_fst hq)))))
      isPolyTime_mulNat
    exact isPolyTime_comp (isPolyTime_pair hscaled (pt_snd (pt_snd (pt_fst (pt_fst hq)))))
      isPolyTime_leNat
  exact isPolyTime_comp (β := ((ℕ × List ℤ) × (ℕ × ℕ)) × List (List ℤ × ℤ))
    hpack (pt_filterCtx isPolyTime_snd hpred)

private lemma mem_nearIntRows_iff (z : Input) (y : List ℚ) (row : List ℤ × ℤ) :
    row ∈ nearIntRows (z, y) ↔
      ∃ i : Fin z.2.length, i ∈ nearRows z y ∧ (intRows z)[i.val]?.getD ([], 0) = row := by
  have hDy : (0 : ℚ) < (yDen z.1 y : ℚ) := by exact_mod_cast yDen_pos z.1 y
  have hP : (0 : ℚ) < (precisionDen z : ℚ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
  simp only [nearIntRows, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hmem, hle⟩
    obtain ⟨idx, hidx_lt, hrow_eq⟩ := List.getElem_of_mem hmem
    have hi_lt : idx < z.2.length := by rw [intRows_length] at hidx_lt; exact hidx_lt
    refine ⟨⟨idx, hi_lt⟩, ?_, ?_⟩
    · have hrow_i : (intRows z)[idx]?.getD ([], 0) = row := by
        rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some, hrow_eq]
      rw [← hrow_i] at hle
      have hleQ : (((intDot ((intRows z)[idx]?.getD ([], 0)).1 (yInt z.1 y) -
          (yDen z.1 y : ℤ) * ((intRows z)[idx]?.getD ([], 0)).2).natAbs * precisionDen z : ℕ) : ℚ) ≤
          (thresholdNat (z, y) : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_mul, intRow_res_natAbs_cast z y ⟨idx, hi_lt⟩, thresholdNat_cast z y] at hleQ
      have hle' : |residual z y ⟨idx, hi_lt⟩| ≤ roundingThreshold z y := by
        have : (yDen z.1 y : ℚ) * (precisionDen z : ℚ) * |residual z y ⟨idx, hi_lt⟩| ≤
            (yDen z.1 y : ℚ) * (precisionDen z : ℚ) * roundingThreshold z y := by linarith
        exact le_of_mul_le_mul_left this (mul_pos hDy hP)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
    · rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some, hrow_eq]
  · rintro ⟨i, hi, rfl⟩
    have hidx_lt : i.val < (intRows z).length := by rw [intRows_length]; exact i.isLt
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]; exact List.getElem_mem hidx_lt
    · have hle := (Finset.mem_filter.mp hi).2
      have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hDy hP).le
      have hleQ : (((intDot ((intRows z)[i.val]?.getD ([], 0)).1 (yInt z.1 y) -
          (yDen z.1 y : ℤ) * ((intRows z)[i.val]?.getD ([], 0)).2).natAbs * precisionDen z : ℕ) : ℚ) ≤
          (thresholdNat (z, y) : ℚ) := by
        rw [Nat.cast_mul, intRow_res_natAbs_cast z y i, thresholdNat_cast z y]
        linarith
      exact_mod_cast hleQ

private def extractBasisStep (B : List (List ℤ × ℤ)) (row : List ℤ × ℤ) : List (List ℤ × ℤ) :=
  let cand := B ++ [row]
  if !decide (bareissDet (gramMatrix (cand.map Prod.fst)) = 0) then cand else B

private def extractBasis (rows : List (List ℤ × ℤ)) : List (List ℤ × ℤ) :=
  rows.foldl extractBasisStep []

private lemma pt_extractBasis : IsPolyTime extractBasis := by
  have hstep : IsPolyTime (fun q : (Bool × List (List ℤ × ℤ)) × (List ℤ × ℤ) =>
      extractBasisStep q.1.2 q.2) := by
    have hq : IsPolyTime (id : ((Bool × List (List ℤ × ℤ)) × (List ℤ × ℤ)) → _) := isPolyTime_id
    have hB := pt_snd (pt_fst hq)
    have hcand : IsPolyTime (fun q : (Bool × List (List ℤ × ℤ)) × (List ℤ × ℤ) =>
        q.1.2 ++ [q.2]) :=
      isPolyTime_comp (isPolyTime_pair hB (isPolyTime_comp (pt_snd hq) isPolyTime_singleton))
        isPolyTime_append
    have hdet : IsPolyTime (fun q : (Bool × List (List ℤ × ℤ)) × (List ℤ × ℤ) =>
        bareissDet (gramMatrix ((q.1.2 ++ [q.2]).map Prod.fst))) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hcand (isPolyTime_map isPolyTime_fst))
        pt_gramMatrix) pt_bareissDet
    have hc := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair hdet (isPolyTime_const (0 : ℤ))) pt_eqInt)
      pt_not
    exact isPolyTime_ite hc hcand hB
  have hfold : IsPolyTime (fun p : Bool × List (List ℤ × ℤ) =>
      p.2.foldl extractBasisStep []) := by
    refine isPolyTime_foldlCtx (α := Bool) (β := List (List ℤ × ℤ)) (γ := List ℤ × ℤ)
      (isPolyTime_const []) hstep Polynomial.X ?_
    intro b done rem
    have hle : ∀ l : List (List ℤ × ℤ),
        (bitEncode (l.foldl extractBasisStep [])).length ≤ (bitEncode l).length := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp [bitEncode_nil]
      | append_singleton xs x ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bitEncode_append, List.length_append]
        set acc := xs.foldl extractBasisStep []
        change (bitEncode (if !decide (bareissDet (gramMatrix ((acc ++ [x]).map Prod.fst)) = 0)
            then acc ++ [x] else acc)).length ≤ _
        split_ifs
        · rw [bitEncode_append, List.length_append]; omega
        · omega
    have h1 := hle done
    have h2 : (bitEncode done).length ≤ (bitEncode (done ++ rem)).length := by
      rw [bitEncode_append, List.length_append]; omega
    have h3 : (bitEncode (done ++ rem)).length ≤ (bitEncode (b, done ++ rem)).length := by
      rw [bitEncode_pair, List.length_append]; omega
    change (bitEncode (done.foldl extractBasisStep [])).length ≤ _
    simp only [Polynomial.eval_X]
    omega
  exact isPolyTime_comp (β := Bool × List (List ℤ × ℤ))
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hfold

private lemma gram_det_ne_zero_iff_linearIndependent {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    (M * Mᵀ).det ≠ 0 ↔ LinearIndependent ℚ (castMatrix M).row := by
  have hcast : ((M * Mᵀ).det : ℚ) = (castMatrix M * (castMatrix M)ᵀ).det := by
    have h1 : ((M * Mᵀ).det : ℚ) = (castMatrix (M * Mᵀ)).det := (Int.castRingHom ℚ).map_det (M * Mᵀ)
    rw [h1]
    congr 1
    change (M * Mᵀ).map (Int.castRingHom ℚ) = _
    rw [Matrix.map_mul]; rfl
  constructor
  · intro hne
    have hneQ : (castMatrix M * (castMatrix M)ᵀ).det ≠ 0 := by rw [← hcast]; exact_mod_cast hne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (castMatrix M)ᵀ *ᵥ c = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hj
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
    have hgram : (castMatrix M * (castMatrix M)ᵀ) *ᵥ c = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    have hadj := congrArg (fun v => (castMatrix M * (castMatrix M)ᵀ).adjugate *ᵥ v) hgram
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hneQ
  · intro hli
    have hinj : Function.Injective (castMatrix M)ᵀ.mulVec := by
      rwa [Matrix.mulVec_injective_iff, Matrix.col_transpose]
    have hpos : (castMatrix M * (castMatrix M)ᵀ).PosDef := by
      have hp := Matrix.PosDef.conjTranspose_mul_self (castMatrix M)ᵀ hinj
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hp
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
    rw [← hcast] at hunit
    intro hd
    simp [hd] at hunit

private def rowsToMatrix {n : ℕ} (B : List (List ℤ × ℤ)) : Matrix (Fin B.length) (Fin n) ℤ :=
  fun i j => (B[i.val]?.getD ([], 0)).1[j.val]?.getD 0

private lemma bareissDet_gramMatrix_eq {n : ℕ} (B : List (List ℤ × ℤ))
    (hlen : ∀ row ∈ B, row.1.length = n) :
    bareissDet (gramMatrix (B.map Prod.fst)) =
      (rowsToMatrix (n := n) B * (rowsToMatrix (n := n) B)ᵀ).det := by
  apply bareissDet_eq (rowsToMatrix (n := n) B * (rowsToMatrix (n := n) B)ᵀ)
    (gramMatrix (B.map Prod.fst)) (by simp [gramMatrix])
  intro i j
  simp only [gramMatrix, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
  have hi_len : (B[i.val]).1.length = n := hlen _ (List.getElem_mem i.isLt)
  rw [intDot_eq_sum _ _ hi_len]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowsToMatrix,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.getD_some]

private lemma extractBasis_spec {n : ℕ} (rows : List (List ℤ × ℤ))
    (hlen : ∀ row ∈ rows, row.1.length = n) :
    let B := extractBasis rows
    (∀ row ∈ B, row ∈ rows) ∧
    LinearIndependent ℚ (castMatrix (rowsToMatrix (n := n) B)).row ∧
    ∀ row ∈ rows, (fun j : Fin n => (row.1[j.val]?.getD 0 : ℚ)) ∈
      Submodule.span ℚ (Set.range (castMatrix (rowsToMatrix (n := n) B)).row) := by
  unfold extractBasis
  induction rows using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, ?_, by simp⟩
    rw [Fintype.linearIndependent_iff]; intro c _ i; exact i.elim0
  | append_singleton xs x ih =>
    have hxs : ∀ row ∈ xs, row.1.length = n := fun r hr => hlen r (List.mem_append_left _ hr)
    have hx_len : x.1.length = n := hlen x (List.mem_append_right _ (List.mem_singleton_self x))
    obtain ⟨hsub, hli, hspan⟩ := ih hxs
    set B := xs.foldl extractBasisStep []
    have hB_len : ∀ row ∈ B, row.1.length = n := fun r hr => hxs r (hsub r hr)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep_eq : extractBasisStep B x =
        if !decide (bareissDet (gramMatrix ((B ++ [x]).map Prod.fst)) = 0) then B ++ [x] else B := rfl
    change (∀ row ∈ extractBasisStep B x, row ∈ xs ++ [x]) ∧
      LinearIndependent ℚ (castMatrix (rowsToMatrix (n := n) (extractBasisStep B x))).row ∧
      ∀ row ∈ xs ++ [x], (fun j : Fin n => (row.1[j.val]?.getD 0 : ℚ)) ∈
        Submodule.span ℚ (Set.range (castMatrix (rowsToMatrix (n := n) (extractBasisStep B x))).row)
    rw [hstep_eq]
    have hcand_len : ∀ row ∈ B ++ [x], row.1.length = n := by
      intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact hB_len r hr1
      · rw [List.mem_singleton.mp hr2]; exact hx_len
    by_cases hdet : bareissDet (gramMatrix ((B ++ [x]).map Prod.fst)) = 0
    · have hif : (if (!decide (bareissDet (gramMatrix ((B ++ [x]).map Prod.fst)) = 0)) = true
          then B ++ [x] else B) = B := by
        simp only [hdet, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hif]
      refine ⟨fun r hr => List.mem_append_left _ (hsub r hr), hli, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact hspan r hr1
      · rw [List.mem_singleton.mp hr2]
        rw [bareissDet_gramMatrix_eq (n := n) (B ++ [x]) hcand_len] at hdet
        have hnotli : ¬ LinearIndependent ℚ (castMatrix (rowsToMatrix (n := n) (B ++ [x]))).row := by
          intro h; exact ((gram_det_ne_zero_iff_linearIndependent _).mpr h) hdet
        rw [Fintype.linearIndependent_iff] at hnotli
        push Not at hnotli
        obtain ⟨c, hcsum, idx, hci⟩ := hnotli
        have hlen_c : (B ++ [x]).length = B.length + 1 := by simp
        let e : Fin (B.length + 1) ≃ Fin (B ++ [x]).length := finCongr hlen_c.symm
        let c' : Fin (B.length + 1) → ℚ := c ∘ e
        have hsum' : (∑ i : Fin B.length, c' i.castSucc • (castMatrix (rowsToMatrix (n := n) B)).row i) +
            c' (Fin.last B.length) • (fun j : Fin n => (x.1[j.val]?.getD 0 : ℚ)) = 0 := by
          have h1 := Equiv.sum_comp e (fun i => c i • (castMatrix (rowsToMatrix (n := n) (B ++ [x]))).row i)
          rw [hcsum] at h1
          rw [Fin.sum_univ_castSucc] at h1
          rw [← h1]
          congr 1
          · apply Finset.sum_congr rfl
            intro i _
            congr 1
            funext j
            simp [castMatrix, rowsToMatrix, e, List.getElem?_append_left i.isLt]
          · congr 1
            funext j
            simp [castMatrix, rowsToMatrix, e, List.getElem?_append_right le_rfl]
        have hlast_ne : c' (Fin.last B.length) ≠ 0 := by
          intro hlast0
          rw [hlast0, zero_smul, add_zero] at hsum'
          have hall0 := (Fintype.linearIndependent_iff.mp hli) (fun i => c' i.castSucc) hsum'
          have hidx_eq : e (e.symm idx) = idx := e.apply_symm_apply idx
          cases hfin : e.symm idx using Fin.lastCases with
          | last =>
            have : c idx = 0 := by rw [← hidx_eq, hfin]; exact hlast0
            exact hci this
          | cast i =>
            have : c idx = 0 := by rw [← hidx_eq, hfin]; exact hall0 i
            exact hci this
        have hx_eq : (fun j : Fin n => (x.1[j.val]?.getD 0 : ℚ)) =
            ∑ i : Fin B.length, (-(c' i.castSucc) / c' (Fin.last B.length)) •
              (castMatrix (rowsToMatrix (n := n) B)).row i := by
          funext j
          have hj := congrFun hsum' j
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            div_mul_eq_mul_div] at hj ⊢
          rw [← Finset.sum_div]
          have hneg : ∑ i : Fin B.length, (-c' i.castSucc * (castMatrix (rowsToMatrix (n := n) B)).row i j) =
              -(∑ i : Fin B.length, c' i.castSucc * (castMatrix (rowsToMatrix (n := n) B)).row i j) := by
            simp [Finset.sum_neg_distrib]
          rw [hneg]
          field_simp [hlast_ne]
          linarith
        rw [hx_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hif : (if (!decide (bareissDet (gramMatrix ((B ++ [x]).map Prod.fst)) = 0)) = true
          then B ++ [x] else B) = B ++ [x] := by
        simp only [hdet, decide_false, Bool.not_false, ↓reduceIte]
      rw [hif]
      rw [bareissDet_gramMatrix_eq (n := n) (B ++ [x]) hcand_len] at hdet
      have hli_cand := (gram_det_ne_zero_iff_linearIndependent _).mp hdet
      have hspan_sub : Submodule.span ℚ (Set.range (castMatrix (rowsToMatrix (n := n) B)).row) ≤
          Submodule.span ℚ (Set.range (castMatrix (rowsToMatrix (n := n) (B ++ [x]))).row) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩, ?_⟩
        funext j
        simp [castMatrix, rowsToMatrix, List.getElem?_append_left i.isLt]
      refine ⟨?_, hli_cand, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr1 | hr2
        · exact List.mem_append_left _ (hsub r hr1)
        · exact List.mem_append_right _ hr2
      · intro r hr
        rcases List.mem_append.mp hr with hr1 | hr2
        · exact hspan_sub (hspan r hr1)
        · rw [List.mem_singleton.mp hr2]
          refine Submodule.subset_span ⟨⟨B.length, by simp⟩, ?_⟩
          funext j
          simp [castMatrix, rowsToMatrix, List.getElem?_append_right le_rfl]

/-- Round by projecting onto the equations of the rows whose residual lies below the first
threshold with an empty multiplicative interval above it, using fraction-free Gram-matrix
basis selection and Cramer's rule. -/
private def roundPoint (zy : Input × List ℚ) : List ℚ :=
  let basis := extractBasis (nearIntRows zy)
  let Bmat := basis.map Prod.fst
  let G := gramMatrix Bmat
  let DG := bareissDet G
  let Dy := yDen zy.1.1 zy.2
  let yI := yInt zy.1.1 zy.2
  let rInt := basis.map fun row => (Dy : ℤ) * row.2 - intDot row.1 yI
  let w := (List.range basis.length).map fun i => bareissDet (replaceCol G i rInt)
  let denom : ℤ := (Dy : ℤ) * DG
  (List.range zy.1.1.length).map fun j =>
    let colJ := Bmat.map fun row => row[j]?.getD 0
    ((yI[j]?.getD 0 * DG + intDot colJ w : ℤ) : ℚ) / (denom : ℚ)

private lemma roundPoint_poly : IsPolyTime roundPoint := by
  have hbasis : IsPolyTime (fun zy : Input × List ℚ => extractBasis (nearIntRows zy)) :=
    isPolyTime_comp pt_nearIntRows pt_extractBasis
  have hBmat : IsPolyTime (fun zy : Input × List ℚ => (extractBasis (nearIntRows zy)).map Prod.fst) :=
    isPolyTime_comp hbasis (isPolyTime_map isPolyTime_fst)
  have hG : IsPolyTime (fun zy : Input × List ℚ => gramMatrix ((extractBasis (nearIntRows zy)).map Prod.fst)) :=
    isPolyTime_comp hBmat pt_gramMatrix
  have hDG : IsPolyTime (fun zy : Input × List ℚ =>
      bareissDet (gramMatrix ((extractBasis (nearIntRows zy)).map Prod.fst))) :=
    isPolyTime_comp hG pt_bareissDet
  have hDy : IsPolyTime (fun zy : Input × List ℚ => yDen zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yDen
  have hyI : IsPolyTime (fun zy : Input × List ℚ => yInt zy.1.1 zy.2) :=
    isPolyTime_comp (β := List Bool × List ℚ) (isPolyTime_pair (pt_fst isPolyTime_fst) isPolyTime_snd) pt_yInt
  have hrInt : IsPolyTime (fun zy : Input × List ℚ =>
      (extractBasis (nearIntRows zy)).map fun row =>
        (yDen zy.1.1 zy.2 : ℤ) * row.2 - intDot row.1 (yInt zy.1.1 zy.2)) := by
    have hpack := isPolyTime_pair (isPolyTime_pair hDy hyI) hbasis
    have hstep : IsPolyTime (fun q : ((ℕ × List ℤ) × List (List ℤ × ℤ)) × (List ℤ × ℤ) =>
        (q.1.1.1 : ℤ) * q.2.2 - intDot q.2.1 q.1.1.2) := by
      have hq : IsPolyTime (id : (((ℕ × List ℤ) × List (List ℤ × ℤ)) × (List ℤ × ℤ)) → _) :=
        isPolyTime_id
      have hDyZ := isPolyTime_comp (pt_fst (pt_fst (pt_fst hq))) isPolyTime_natToInt
      have hmul := isPolyTime_comp (isPolyTime_pair hDyZ (pt_snd (pt_snd hq))) isPolyTime_mulInt
      have hdot := isPolyTime_comp (isPolyTime_pair (pt_fst (pt_snd hq)) (pt_snd (pt_fst (pt_fst hq))))
        pt_intDot
      exact isPolyTime_comp (isPolyTime_pair hmul hdot) isPolyTime_subInt
    exact isPolyTime_comp hpack (isPolyTime_mapCtx isPolyTime_snd hstep)
  have hw : IsPolyTime (fun zy : Input × List ℚ =>
      (List.range (extractBasis (nearIntRows zy)).length).map fun i =>
        bareissDet (replaceCol (gramMatrix ((extractBasis (nearIntRows zy)).map Prod.fst)) i
          ((extractBasis (nearIntRows zy)).map fun row =>
            (yDen zy.1.1 zy.2 : ℤ) * row.2 - intDot row.1 (yInt zy.1.1 zy.2)))) := by
    have hpack := isPolyTime_pair (isPolyTime_pair hG hrInt) hbasis
    have hidx : IsPolyTime (fun q : (List (List ℤ) × List ℤ) × List (List ℤ × ℤ) =>
        List.range q.2.length) :=
      isPolyTime_comp (β := List (List ℤ × ℤ)) isPolyTime_snd isPolyTime_listIndices
    have hentry : IsPolyTime (fun r : ((List (List ℤ) × List ℤ) × List (List ℤ × ℤ)) × ℕ =>
        bareissDet (replaceCol r.1.1.1 r.2 r.1.1.2)) :=
      isPolyTime_comp
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_pair (pt_fst (pt_fst isPolyTime_fst)) isPolyTime_snd)
            (pt_snd (pt_fst isPolyTime_fst)))
          pt_replaceCol)
        pt_bareissDet
    exact isPolyTime_comp hpack (isPolyTime_mapCtx hidx hentry)
  have hdenom : IsPolyTime (fun zy : Input × List ℚ =>
      (yDen zy.1.1 zy.2 : ℤ) * bareissDet (gramMatrix ((extractBasis (nearIntRows zy)).map Prod.fst))) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hDy isPolyTime_natToInt) hDG) isPolyTime_mulInt
  have hpackAll := isPolyTime_pair
    (isPolyTime_pair (isPolyTime_pair hyI hDG) (isPolyTime_pair hBmat hw))
    (isPolyTime_pair hdenom (pt_fst isPolyTime_fst))
  have hidxAll : IsPolyTime (fun P : ((List ℤ × ℤ) × (List (List ℤ) × List ℤ)) × (ℤ × List Bool) =>
      List.range P.2.2.length) :=
    isPolyTime_comp (β := List Bool) (pt_snd isPolyTime_snd) isPolyTime_listIndices
  have hentryAll : IsPolyTime (fun Q : (((List ℤ × ℤ) × (List (List ℤ) × List ℤ)) × (ℤ × List Bool)) × ℕ =>
      let colJ := Q.1.1.2.1.map fun row => row[Q.2]?.getD 0
      ((Q.1.1.1.1[Q.2]?.getD 0 * Q.1.1.1.2 + intDot colJ Q.1.1.2.2 : ℤ) : ℚ) / (Q.1.2.1 : ℚ)) := by
    have hQ : IsPolyTime (id : ((((List ℤ × ℤ) × (List (List ℤ) × List ℤ)) × (ℤ × List Bool)) × ℕ) → _) :=
      isPolyTime_id
    have hyIj := isPolyTime_comp
      (isPolyTime_pair (pt_fst (pt_fst (pt_fst (pt_fst hQ)))) (pt_snd hQ))
      (isPolyTime_listGetD (0 : ℤ))
    have hDG' := pt_snd (pt_fst (pt_fst (pt_fst hQ)))
    have hBmat' := pt_fst (pt_snd (pt_fst (pt_fst hQ)))
    have hw' := pt_snd (pt_snd (pt_fst (pt_fst hQ)))
    have hdenom' := pt_fst (pt_snd (pt_fst hQ))
    have hcolJ : IsPolyTime (fun Q : (((List ℤ × ℤ) × (List (List ℤ) × List ℤ)) × (ℤ × List Bool)) × ℕ =>
        Q.1.1.2.1.map fun row => row[Q.2]?.getD 0) :=
      isPolyTime_mapCtx hBmat'
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd (pt_snd isPolyTime_fst))
          (isPolyTime_listGetD (0 : ℤ)))
    have hnum := isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_pair hyIj hDG') isPolyTime_mulInt)
        (isPolyTime_comp (isPolyTime_pair hcolJ hw') pt_intDot))
      isPolyTime_addInt
    exact isPolyTime_comp (isPolyTime_pair hnum hdenom') pt_divIntIntRat
  exact isPolyTime_comp (β := ((List ℤ × ℤ) × (List (List ℤ) × List ℤ)) × (ℤ × List Bool))
    hpackAll (isPolyTime_mapCtx hidxAll hentryAll)

private lemma roundPoint_eq_of_affineProjection (z : Input) (y : List ℚ)
    (x : Fin z.1.length → ℚ)
    (hproj : affineProjection (coeffMatrix z) (coeffRhs z) (nearRows z y) (coordinateVector z y) x) :
    roundPoint (z, y) = List.ofFn x := by
  let S := nearRows z y
  let nr := nearIntRows (z, y)
  have hnr_len : ∀ row ∈ nr, row.1.length = z.1.length := by
    intro row hrow
    obtain ⟨i, _, hi⟩ := (mem_nearIntRows_iff z y row).mp hrow
    rw [← hi]; exact (intRows_get z i).1
  obtain ⟨hB_sub, hB_li, hB_span⟩ := extractBasis_spec nr hnr_len
  set B := extractBasis nr
  have hB_len : ∀ row ∈ B, row.1.length = z.1.length := fun r hr => hnr_len r (hB_sub r hr)
  let BM : Matrix (Fin B.length) (Fin z.1.length) ℤ := rowsToMatrix (n := z.1.length) B
  let G : Matrix (Fin B.length) (Fin B.length) ℤ := BM * BMᵀ
  let DG : ℤ := G.det
  have hDG_eq : bareissDet (gramMatrix (B.map Prod.fst)) = DG :=
    bareissDet_gramMatrix_eq (n := z.1.length) B hB_len
  have hDG_ne : DG ≠ 0 := (gram_det_ne_zero_iff_linearIndependent BM).mpr hB_li
  have hDG_neQ : (DG : ℚ) ≠ 0 := by exact_mod_cast hDG_ne
  have hDy_pos : (0 : ℚ) < (yDen z.1 y : ℚ) := by exact_mod_cast yDen_pos z.1 y
  have hDy_neQ : (yDen z.1 y : ℚ) ≠ 0 := ne_of_gt hDy_pos
  let rVec : Fin B.length → ℤ := fun i =>
    (yDen z.1 y : ℤ) * (B[i.val]?.getD ([], 0)).2 - intDot (B[i.val]?.getD ([], 0)).1 (yInt z.1 y)
  let wVec : Fin B.length → ℤ := Matrix.cramer G rVec
  let uVec : Fin B.length → ℚ := fun i => (wVec i : ℚ) / ((yDen z.1 y : ℚ) * (DG : ℚ))
  let xAlg : Fin z.1.length → ℚ := coordinateVector z y + (castMatrix BM)ᵀ *ᵥ uVec
  have hround_eq : roundPoint (z, y) = List.ofFn xAlg := by
    apply List.ext_getElem (by simp [roundPoint])
    intro j hj1 hj2
    simp only [roundPoint, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hDG_eq' : bareissDet (gramMatrix (B.map Prod.fst)) = DG := hDG_eq
    change ((yInt z.1 y)[j]?.getD 0 * bareissDet (gramMatrix (B.map Prod.fst)) +
        intDot ((B.map Prod.fst).map fun row => row[j]?.getD 0)
          ((List.range B.length).map fun i =>
            bareissDet (replaceCol (gramMatrix (B.map Prod.fst)) i
              (B.map fun row => (yDen z.1 y : ℤ) * row.2 - intDot row.1 (yInt z.1 y)))) : ℤ) /
        (((yDen z.1 y : ℤ) * bareissDet (gramMatrix (B.map Prod.fst)) : ℤ) : ℚ) =
      xAlg ⟨j, by simpa using hj2⟩
    rw [hDG_eq']
    have hw_eq (i : Fin B.length) :
        bareissDet (replaceCol (gramMatrix (B.map Prod.fst)) i.val
          (B.map fun row => (yDen z.1 y : ℤ) * row.2 - intDot row.1 (yInt z.1 y))) = wVec i := by
      rw [show wVec i = (G.updateCol i rVec).det from Matrix.cramer_apply G rVec i]
      apply bareissDet_eq (G.updateCol i rVec) _ (by simp [replaceCol, gramMatrix])
      intro a b
      simp only [replaceCol, gramMatrix, List.getElem?_map, List.getElem?_range a.isLt,
        List.getElem?_eq_getElem a.isLt, Option.map_some, Option.getD_some,
        List.length_map, List.getElem?_range b.isLt, List.getElem?_eq_getElem b.isLt]
      by_cases hbi : b = i
      · subst hbi
        simp only [decide_eq_true_eq, ↓reduceIte, Matrix.updateCol_self, rVec,
          List.getElem?_eq_getElem a.isLt, Option.getD_some]
      · have hne : b.val ≠ i.val := fun h => hbi (Fin.ext h)
        simp only [decide_eq_true_eq, hne, ↓reduceIte, Matrix.updateCol_ne hbi]
        have ha_len : (B[a.val]).1.length = z.1.length := hB_len _ (List.getElem_mem a.isLt)
        rw [intDot_eq_sum _ _ ha_len]
        simp only [G, Matrix.mul_apply, Matrix.transpose_apply, BM, rowsToMatrix,
          List.getElem?_eq_getElem a.isLt, List.getElem?_eq_getElem b.isLt, Option.getD_some]
    have hdot_eq : intDot ((B.map Prod.fst).map fun row => row[j]?.getD 0)
        ((List.range B.length).map fun i =>
          bareissDet (replaceCol (gramMatrix (B.map Prod.fst)) i
            (B.map fun row => (yDen z.1 y : ℤ) * row.2 - intDot row.1 (yInt z.1 y)))) =
        ∑ i : Fin B.length, BM i ⟨j, by simpa using hj2⟩ * wVec i := by
      rw [intDot_eq_sum (n := B.length) _ _ (by simp)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_range i.isLt,
        Option.map_some, Option.getD_some, hw_eq i, BM, rowsToMatrix]
    rw [hdot_eq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, xAlg, Pi.add_apply,
      coordinateVector, Matrix.mulVec, dotProduct, Matrix.transpose_apply, castMatrix,
      Matrix.map_apply, Int.coe_castRingHom, uVec]
    rw [yInt_cast z.1 y ⟨j, by simpa using hj2⟩]
    rw [add_div, Finset.sum_div]
    congr 1
    · field_simp [hDy_neQ, hDG_neQ]
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [hround_eq]
  congr 1
  have hB_in_S (i : Fin B.length) :
      ∃ idx : Fin z.2.length, idx ∈ S ∧
        (castMatrix BM).row i = (castMatrix (coeffMatrix z)).row idx ∧
        ((B[i.val]?.getD ([], 0)).2 : ℚ) = (coeffRhs z idx : ℚ) := by
    have hmem : B[i.val] ∈ nr := hB_sub _ (List.getElem_mem i.isLt)
    obtain ⟨idx, hidx_S, hidx_eq⟩ := (mem_nearIntRows_iff z y B[i.val]).mp hmem
    refine ⟨idx, hidx_S, ?_, ?_⟩
    · funext j
      simp only [castMatrix, Matrix.row_apply, Matrix.map_apply, Int.coe_castRingHom, BM, rowsToMatrix,
        List.getElem?_eq_getElem i.isLt, Option.getD_some, ← hidx_eq, (intRows_get z idx).2.1 j]
    · simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some, ← hidx_eq, (intRows_get z idx).2.2]
  have hspan_eq : Submodule.span ℚ (Set.range (castMatrix BM).row) =
      Submodule.span ℚ ((castMatrix (coeffMatrix z)).row '' (↑S : Set (Fin z.2.length))) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨idx, hidx_S, hrow_eq, _⟩ := hB_in_S i
      rw [hrow_eq]
      exact Submodule.subset_span ⟨idx, hidx_S, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨idx, hidx_S, rfl⟩
      have hmem : (intRows z)[idx.val]?.getD ([], 0) ∈ nr :=
        (mem_nearIntRows_iff z y _).mpr ⟨idx, hidx_S, rfl⟩
      have hsp := hB_span _ hmem
      have hveq : (fun j : Fin z.1.length => (((intRows z)[idx.val]?.getD ([], 0)).1[j.val]?.getD 0 : ℚ)) =
          (castMatrix (coeffMatrix z)).row idx := by
        funext j
        simp only [castMatrix, Matrix.row_apply, Matrix.map_apply, Int.coe_castRingHom,
          (intRows_get z idx).2.1 j]
      rwa [← hveq]
  have hrVec_cast (i : Fin B.length) :
      (rVec i : ℚ) = (yDen z.1 y : ℚ) * (((B[i.val]?.getD ([], 0)).2 : ℚ) -
        (castMatrix BM *ᵥ coordinateVector z y) i) := by
    have hi_len : (B[i.val]?.getD ([], 0)).1.length = z.1.length := by
      rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact hB_len _ (List.getElem_mem i.isLt)
    simp only [rVec, Int.cast_sub, Int.cast_mul, Int.cast_natCast, intDot_eq_sum _ _ hi_len,
      Int.cast_sum, Matrix.mulVec, dotProduct, castMatrix, Matrix.map_apply, Int.coe_castRingHom,
      BM, rowsToMatrix, coordinateVector]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [yInt_cast z.1 y j]
    ring
  have hGu : castMatrix G *ᵥ uVec = fun i =>
      (((B[i.val]?.getD ([], (0 : ℤ))).2 : ℤ) : ℚ) - (castMatrix BM *ᵥ coordinateVector z y) i := by
    have hcram : G *ᵥ wVec = DG • rVec := Matrix.mulVec_cramer G rVec
    have hcramQ : castMatrix G *ᵥ (fun i => (wVec i : ℚ)) = (DG : ℚ) • (fun i => (rVec i : ℚ)) := by
      ext i
      have h1 := ((Int.castRingHom ℚ).map_mulVec G wVec i).symm
      change (castMatrix G *ᵥ fun j => (wVec j : ℚ)) i = ((G *ᵥ wVec) i : ℚ) at h1
      rw [h1, hcram]
      simp
    have hu_smul : uVec = ((yDen z.1 y : ℚ) * (DG : ℚ))⁻¹ • (fun i => (wVec i : ℚ)) := by
      funext i; simp [uVec, div_eq_inv_mul]
    rw [hu_smul, Matrix.mulVec_smul, hcramQ, smul_smul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, hrVec_cast i]
    field_simp [hDy_neQ, hDG_neQ]
  have hxAlg_eq (i : Fin B.length) : (castMatrix BM *ᵥ xAlg) i = ((B[i.val]?.getD ([], 0)).2 : ℚ) := by
    have hG_cast : castMatrix G = castMatrix BM * (castMatrix BM)ᵀ := by
      change (BM * BMᵀ).map (Int.castRingHom ℚ) = _
      rw [Matrix.map_mul]; rfl
    simp only [xAlg, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hG_cast, hGu, Pi.add_apply,
      add_sub_cancel]
  have hx_eq (i : Fin B.length) : (castMatrix BM *ᵥ x) i = ((B[i.val]?.getD ([], 0)).2 : ℚ) := by
    obtain ⟨idx, hidx_S, hrow_eq, hrhs_eq⟩ := hB_in_S i
    change (castMatrix BM).row i ⬝ᵥ x = _
    rw [hrow_eq, hrhs_eq]
    exact hproj.1 idx hidx_S
  have hxAlg_span : xAlg - coordinateVector z y ∈ Submodule.span ℚ (Set.range (castMatrix BM).row) := by
    have hsum : xAlg - coordinateVector z y = ∑ i : Fin B.length, uVec i • (castMatrix BM).row i := by
      ext j
      simp only [xAlg, add_sub_cancel_left, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdiff_span : xAlg - x ∈ Submodule.span ℚ (Set.range (castMatrix BM).row) := by
    have h1 : x - coordinateVector z y ∈ Submodule.span ℚ (Set.range (castMatrix BM).row) := by
      rw [hspan_eq]; exact hproj.2
    have h2 := Submodule.sub_mem _ hxAlg_span h1
    simpa only [sub_sub_sub_cancel_right] using h2
  have hdiff_orth : ∀ i ∈ (Finset.univ : Finset (Fin B.length)),
      (castMatrix BM).row i ⬝ᵥ (xAlg - x) = 0 := by
    intro i _
    change (castMatrix BM *ᵥ (xAlg - x)) i = 0
    rw [Matrix.mulVec_sub, Pi.sub_apply, hxAlg_eq i, hx_eq i, sub_self]
  have hmem' : xAlg - x ∈ Submodule.span ℚ ((castMatrix BM).row '' (↑(Finset.univ : Finset (Fin B.length)) : Set (Fin B.length))) := by
    simpa only [Finset.coe_univ, Set.image_univ] using hdiff_span
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (row_span_orthogonal _ Finset.univ hdiff_orth hmem'))

private lemma residual_eq (z : Input) (y : List ℚ) (i : Fin z.2.length) :
    residual z y i =
      (commonDen z : ℚ) * (rowDot z.1.length (z.2.get i).1 y - (z.2.get i).2) := by
  unfold residual coordinateVector rowDot
  change (∑ j, (coeffMatrix z i j : ℚ) * y[j.val]?.getD 0) - (coeffRhs z i : ℚ) = _
  simp only [coeffRhs, coeffMatrix, integralEntry_cast, coefficients, Fin.cases_zero,
    Fin.cases_succ, mul_assoc, ← Finset.mul_sum, mul_sub]

private theorem roundPoint_sound (d : List Bool) (cons : List Row) (y : List ℚ)
    (_hy : y.length = d.length)
    (_hbound : ∀ j : Fin d.length, |y[j.val]?.getD 0| ≤ radius (d, cons))
    (hrelax : ∀ r ∈ (perturb (d, cons)).1.2, rowDot d.length r.1 y ≤ r.2) :
    (roundPoint ((d, cons), y)).length = d.length ∧
      ∀ r ∈ cons, rowDot d.length r.1 (roundPoint ((d, cons), y)) ≤ r.2 := by
  classical
  let z : Input := (d, cons)
  let A := coeffMatrix z
  let b := coeffRhs z
  let v := coordinateVector z y
  let T := roundingThreshold z y
  let S := nearRows z y
  let K := gain z
  have ht := threshold_spec (fun i => |residual z y i|) (scaledPrecision z) K
    (scaledPrecision_pos z).le (gain_ge_one z)
  change scaledPrecision z ≤ T ∧ T ≤ scaledPrecision z * K ^ z.2.length ∧
    ∀ i, T < |residual z y i| → K * T < |residual z y i| at ht
  have hT : 0 ≤ T := (scaledPrecision_pos z).le.trans ht.1
  have hK : 1 ≤ K := gain_ge_one z
  have hsize := size_bounds z
  have hH := magnitude_ge_size z
  have h2 : 2 ≤ magnitude z := hsize.1.trans hH
  have hdim : z.1.length ≤ size z := by omega
  have hA (i j) : (A i j).natAbs ≤ magnitude z :=
    (integralEntry_bound z i j.succ).trans (integralBound_le_magnitude z)
  have hsmall : K * T < 1 :=
    (mul_le_mul_of_nonneg_left ht.2.1 (by linarith)).trans_lt (scaledPrecision_tiny z)
  obtain ⟨x, hproj, hdist⟩ := projection_near A b S v hdim hH h2 hA T hT
    (fun i hi => (Finset.mem_filter.mp hi).2) hsmall
  have hchoice : roundPoint ((d, cons), y) = List.ofFn x :=
    roundPoint_eq_of_affineProjection (d, cons) y x hproj
  rw [hchoice]
  refine ⟨List.length_ofFn, ?_⟩
  intro r hr
  obtain ⟨i, hi⟩ := List.get_of_mem hr
  change z.2.get i = r at hi
  have hsat : (castMatrix A *ᵥ x) i ≤ (b i : ℚ) := by
    by_cases his : i ∈ S
    · exact (hproj.1 i his).le
    · have hnot : T < |residual z y i| := by
        have h : ¬ |residual z y i| ≤ T := fun h =>
          his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact lt_of_not_ge h
      have hfar := ht.2.2 i hnot
      have hrel : residual z y i ≤ scaledPrecision z := by
        have hm : (normalize d.length r.1, r.2 + precision z) ∈ (perturb (d, cons)).1.2 :=
          List.mem_map.mpr ⟨r, hr, rfl⟩
        have h := hrelax _ hm
        change rowDot d.length (normalize d.length r.1) y ≤ r.2 + precision z at h
        rw [normalized_dot] at h
        rw [residual_eq, hi, scaledPrecision, mul_comm (precision z)]
        exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by simpa only [add_comm] using h))
          (Nat.cast_nonneg _)
      have hneg : residual z y i < 0 := by
        have hm : T ≤ K * T := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hT
        by_contra! h
        rw [abs_of_nonneg h] at hfar
        linarith [ht.1]
      rw [abs_of_neg hneg] at hfar
      have hChange : |(castMatrix A *ᵥ x) i - (castMatrix A *ᵥ v) i| ≤ K * T := by
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
        let H := (magnitude z : ℚ)
        have hH' : (z.1.length : ℚ) ≤ H := Nat.cast_le.mpr (hdim.trans hH)
        have h1 : 1 ≤ H := Nat.one_le_cast.mpr (by omega : 1 ≤ magnitude z)
        have hrow (j) : |(castMatrix A).row i j| ≤ H := by
          change |(A i j : ℚ)| ≤ H
          rw [natAbs_cast_rat]
          exact Nat.cast_le.mpr (hA i j)
        have h := abs_dot_le ((castMatrix A).row i) (x - v) H (H ^ (4 * size z + 3) * T)
          hrow hdist (by positivity)
        change |(castMatrix A *ᵥ (x - v)) i| ≤ _ at h
        simp only [Fintype.card_fin] at h
        refine h.trans ?_
        calc
          _ ≤ H * H * (H ^ (4 * size z + 3) * T) := by gcongr
          _ = H ^ (4 * size z + 5) * T := by
            rw [show 4 * size z + 5 = (4 * size z + 3) + 2 by omega,
              pow_add H (4 * size z + 3) 2, pow_two]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hT
      have hdiff := (abs_le.mp hChange).2
      change K * T < -((castMatrix A *ᵥ v) i - (b i : ℚ)) at hfar
      linarith
  have h := (integral_system_iff z x i).mp hsat
  rw [hi] at h
  simpa only [rowDot, list_ofFn_getD] using h

end OMA.LPExactRounding

open OMA.LPExactRounding in
theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H2_R2_H1_R1.H1 := by
  refine ⟨perturb, roundPoint, perturb_poly, roundPoint_poly, fun d cons => ?_⟩
  refine ⟨?_, ?_, ?_, perturb_complete d cons, roundPoint_sound d cons⟩
  · change 0 < boxWidth (d, cons)
    unfold boxWidth precision precisionDen magnitude
    positivity
  · change 0 < radius (d, cons)
    unfold radius
    positivity
  · change ∀ r ∈ (perturb (d, cons)).1.2, r.1.length = d.length
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    simp [OMA.LPExactRounding.normalize]
