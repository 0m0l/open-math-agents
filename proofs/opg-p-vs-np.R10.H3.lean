import OMAReductions.R_opg_p_vs_np_R10

-- Credit: @longvvy

/-!
# Supplying a unary budget and removing the answer tag

Use the intermediate encoding (x,m) ↦ encodeBitsWithEnd x ++ 0^m.
A fixed machine changes m to m * |x| + c by sweeping a saved copy
of x once for each input zero. Composing these machines gives the
power by induction, with the offset added only in the last stage.
The intermediate encoding then agrees exactly with the verifier input.

The composition lemmas below are adapted from our previous
ComplexityTheory.P_eq_BPP.R4.H2.R1.H3 proof. They use the Apache-2.0
development at
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R3.H2.lean
(blob 5eb2c5a9565b244629f8bfc8313280ff688ab71f, based in turn on
ComplexityTheory.P_ne_NP.R5.H1).
-/

open Computability StateTransition Turing OMA.S_opg_p_vs_np

namespace OMA.UnaryBudget

section TM2Engine

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/- ### Composition for `Bool`-Alphabet Machines (`IsPolyTime`) -/

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]; cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]; cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

theorem tm2_comp_bool
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun | .inl () => .scratch | .inr (.inl k) => .left k | .inr (.inr k) => .right k
        invFun := fun | .scratch => .inl () | .left k => .inr (.inl k) | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1 | .inl 1 => .rev2 | .inl 2 => .done
          | .inr (.inl l) => .left l | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0 | .rev2 => .inl 1 | .done => .inl 2
          | .left l => .inr (.inl l) | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_left]; congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]; congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]; congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h; exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
        rw [hhalt_eq]; exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]; exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

end Composition
end TM2Engine

private inductive Tape
  | src | saved | temp | dst
  deriving DecidableEq

private instance : Fintype Tape :=
  ⟨{.src, .saved, .temp, .dst}, by intro k; cases k <;> simp⟩

private inductive Phase
  | raw | decode | next | emit | rewind | write
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.raw, .decode, .next, .emit, .rewind, .write}, by intro k; cases k <;> simp⟩

private abbrev Instr := TM2.Stmt (fun _ : Tape => Bool) Phase (Option Bool)
private abbrev Config := TM2.Cfg (fun _ : Tape => Bool) Phase (Option Bool)

private def mkStack (a b d e : List Bool) : Tape → List Bool
  | .src => a
  | .saved => b
  | .temp => d
  | .dst => e

private def cfg (l : Phase) (a b d e : List Bool) : Config :=
  ⟨some l, none, mkStack a b d e⟩

private def done (out : List Bool) : Config := ⟨none, none, mkStack [] [] [] out⟩

private def jump (l : Phase) : Instr := .load (fun _ => none) (.goto fun _ => l)

/-- The offset is compiled into the finite program. -/
private def zeros : ℕ → Instr
  | 0 => jump .write
  | n + 1 => .push .dst (fun _ => false) (zeros n)

private def prog (c : ℕ) : Phase → Instr
  | .raw => .pop .src (fun _ b => b)
      (.branch Option.isSome
        (.push .saved (fun v => v.getD false) (jump .raw))
        (zeros (c + 2)))
  | .decode => .pop .src (fun _ b => b)
      (.branch (fun v => v == some true)
        (.pop .src (fun _ b => b) (.push .saved (fun v => v.getD false) (jump .decode)))
        (jump .next))
  | .next => .pop .src (fun _ b => b)
      (.branch Option.isSome (jump .emit) (zeros (c + 1)))
  | .emit => .pop .saved (fun _ b => b)
      (.branch Option.isSome
        (.push .temp (fun v => v.getD false) (.push .dst (fun _ => false) (jump .emit)))
        (jump .rewind))
  | .rewind => .pop .temp (fun _ b => b)
      (.branch Option.isSome (.push .saved (fun v => v.getD false) (jump .rewind))
        (jump .next))
  | .write => .pop .saved (fun _ b => b)
      (.branch Option.isSome
        (.push .dst (fun v => v.getD false) (.push .dst (fun _ => true) (jump .write)))
        (.load (fun _ => none) .halt))

private def machine (c : ℕ) (l : Phase) : FinTM2 :=
  { K := Tape, k₀ := .src, k₁ := .dst, Γ := fun _ => Bool, Λ := Phase, main := l,
    σ := Option Bool, initialState := none, m := prog c }

private abbrev Run (c : ℕ) (a b : Config) (n : ℕ) :=
  EvalsToInTime (TM2.step (prog c)) a (some b) n

private def chain {c m n : ℕ} {a b d : Config} (ab : Run c a b m) (bd : Run c b d n) :
    Run c a d (m + n) := by
  rw [Nat.add_comm]
  exact ab.trans _ _ _ _ _ _ bd

private lemma zeros_spec (n : ℕ) (v : Option Bool) (a b d e : List Bool) :
    TM2.stepAux (zeros n) v (mkStack a b d e) =
      cfg .write a b d (List.replicate n false ++ e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have hu : Function.update (mkStack a b d e) Tape.dst (false :: e) =
        mkStack a b d (false :: e) := by funext k; cases k <;> rfl
    change TM2.stepAux (zeros n) v (Function.update (mkStack a b d e) Tape.dst (false :: e)) = _
    rw [hu, ih, List.replicate_succ']
    simp only [List.append_assoc, List.singleton_append]

/-- Recreate the escaped prefix from the reversed input. -/
private def write_run (c : ℕ) (r suffix : List Bool) :
    Run c (cfg .write [] r [] suffix)
      (done (r.reverse.flatMap (fun b => [true,b]) ++ suffix)) (r.length + 1) := by
  induction r generalizing suffix with
  | nil =>
    have hs : TM2.step (prog c) (cfg .write [] [] [] suffix) =
        some (done suffix) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_nil, Option.isSome_none,
        cond_false, done]
      congr 2
      funext k
      cases k <;> rfl
    exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b r ih =>
    have hs : TM2.step (prog c) (cfg .write [] (b :: r) [] suffix) =
        some (cfg .write [] r [] (true :: b :: suffix)) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, Option.isSome_some,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    rw [List.reverse_cons, List.flatMap_append, List.append_assoc]
    exact evalsToInTime_step hs (ih (true :: b :: suffix))

private lemma pack (x suffix : List Bool) :
    x.flatMap (fun b => [true,b]) ++ false :: suffix = encodeBitsWithEnd x ++ suffix := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encodeBitsWithEnd, ih]

/-- Move the input bits back, restoring their order before the next sweep. -/
private def rewind_run (c : ℕ) (a r t e : List Bool) :
    Run c (cfg .rewind a r t e) (cfg .next a (t.reverse ++ r) [] e) (t.length + 1) := by
  induction t generalizing r with
  | nil =>
    have hs : TM2.step (prog c) (cfg .rewind a r [] e) = some (cfg .next a r [] e) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_nil, Option.isSome_none,
        cond_false, jump]
      congr 2
      funext k
      cases k <;> rfl
    exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b t ih =>
    have hs : TM2.step (prog c) (cfg .rewind a r (b :: t) e) =
        some (cfg .rewind a (b :: r) t e) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, Option.isSome_some,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalsToInTime_step hs (ih _)

/-- Each bit transferred from saved to temp contributes one output zero. -/
private def emit_run (c : ℕ) (a r t e : List Bool) :
    Run c (cfg .emit a r t e)
      (cfg .rewind a [] (r.reverse ++ t) (List.replicate r.length false ++ e))
      (r.length + 1) := by
  induction r generalizing t e with
  | nil =>
    have hs : TM2.step (prog c) (cfg .emit a [] t e) = some (cfg .rewind a [] t e) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_nil, Option.isSome_none,
        cond_false, jump]
      congr 2
      funext k
      cases k <;> rfl
    exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b r ih =>
    have hs : TM2.step (prog c) (cfg .emit a (b :: r) t e) =
        some (cfg .emit a r (b :: t) (false :: e)) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, Option.isSome_some,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.replicate_succ', List.append_assoc, List.singleton_append]
    exact evalsToInTime_step hs (ih _ _)

/-- Consume all unary symbols. Only the destination and the input counter change. -/
private def multiply_run (c m : ℕ) (r e : List Bool) :
    Run c (cfg .next (List.replicate m false) r [] e)
      (cfg .next [] r [] (List.replicate (m * r.length) false ++ e))
      (m * (2 * r.length + 3)) := by
  induction m generalizing e with
  | zero =>
    simp only [Nat.zero_mul, List.replicate_zero, List.nil_append]
    exact EvalsToInTime.refl _ _
  | succ m ih =>
    let a := List.replicate m false
    have hs : TM2.step (prog c) (cfg .next (false :: a) r [] e) =
        some (cfg .emit a r [] e) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, Option.isSome_some,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    have fwd := emit_run c a r [] e
    rw [List.append_nil] at fwd
    have back := rewind_run c a [] r.reverse (List.replicate r.length false ++ e)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at back
    have run := evalsToInTime_step hs (chain (chain fwd back) (ih _))
    rw [List.replicate_succ, Nat.succ_mul, List.replicate_add, List.append_assoc,
      Nat.succ_mul, show m * (2 * r.length + 3) + (2 * r.length + 3) =
        (r.length + 1 + (r.length + 1) + m * (2 * r.length + 3)) + 1 by omega]
    exact run

private def finish_run (c n : ℕ) (r : List Bool) :
    Run c (cfg .next [] r [] (List.replicate n false))
      (done (encodeBitsWithEnd r.reverse ++ List.replicate (n + c) false))
      (r.length + 2) := by
  have hs : TM2.step (prog c) (cfg .next [] r [] (List.replicate n false)) =
      some (cfg .write [] r [] (false :: List.replicate (n + c) false)) := by
    have hu : Function.update (mkStack [] r [] (List.replicate n false)) Tape.src [] =
        mkStack [] r [] (List.replicate n false) := by funext k; cases k <;> rfl
    simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_nil, Option.isSome_none,
      cond_false, List.tail_nil, hu, zeros_spec, List.replicate_succ, List.cons_append,
      ← List.replicate_add, Nat.add_comm c n]
  have run := write_run c r (false :: List.replicate (n + c) false)
  rw [pack] at run
  exact evalsToInTime_step hs run

private def decode_run (c : ℕ) (x r suffix : List Bool) :
    Run c (cfg .decode (encodeBitsWithEnd x ++ suffix) r [] [])
      (cfg .next suffix (x.reverse ++ r) [] []) (x.length + 1) := by
  induction x generalizing r with
  | nil =>
    have hs : TM2.step (prog c) (cfg .decode (false :: suffix) r [] []) =
        some (cfg .next suffix r [] []) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons,
        show (some false == some true) = false from rfl, cond_false, jump]
      congr 2
      funext k
      cases k <;> rfl
    exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b x ih =>
    let a := encodeBitsWithEnd x ++ suffix
    have hs : TM2.step (prog c) (cfg .decode (true :: b :: a) r [] []) =
        some (cfg .decode a (b :: r) [] []) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, beq_self_eq_true,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalsToInTime_step hs (ih _)

/-- On a raw input, save its bits and seed the counter with one plus the offset. -/
private def raw_run (c : ℕ) (x r : List Bool) :
    Run c (cfg .raw x r [] [])
      (cfg .write [] (x.reverse ++ r) [] (false :: List.replicate (1+c) false))
      (x.length + 1) := by
  induction x generalizing r with
  | nil =>
    have hs : TM2.step (prog c) (cfg .raw [] r [] []) =
        some (cfg .write [] r [] (false :: List.replicate (1+c) false)) := by
      have hu : Function.update (mkStack [] r [] []) Tape.src [] =
          mkStack [] r [] [] := by funext k; cases k <;> rfl
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_nil, Option.isSome_none,
        cond_false, List.tail_nil, hu, zeros_spec, List.append_nil, Nat.add_comm 1 c]
      rfl
    exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b x ih =>
    have hs : TM2.step (prog c) (cfg .raw (b :: x) r [] []) =
        some (cfg .raw x (b :: r) [] []) := by
      simp only [TM2.step, cfg, prog, TM2.stepAux, mkStack, List.head?_cons, Option.isSome_some,
        cond_true, jump]
      congr 2
      funext k
      cases k <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalsToInTime_step hs (ih _)

private lemma machine_poly {α β : Type} {ein : α → List Bool} {eout : β → List Bool}
    {f : α → β} (c : ℕ) (l : Phase) (p : Polynomial ℕ)
    (run : ∀ x, Run c (cfg l (ein x) [] [] []) (done (eout (f x))) (p.eval (ein x).length)) :
    Nonempty (TM2ComputableInPolyTime ein eout f) := by
  have input (a : List Bool) : initList (machine c l) a = cfg l a [] [] [] := by
    unfold initList cfg
    congr 1
    funext k
    cases k <;> rfl
  have output (b : List Bool) : haltList (machine c l) b = done b := by
    unfold haltList done
    congr 1
    funext k
    cases k <;> rfl
  refine ⟨{
    tm := machine c l
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := p
    outputsFun := fun x => by
      change EvalsToInTime (TM2.step (prog c)) (initList (machine c l) (@List.map Bool Bool id (ein x)))
        (some (haltList (machine c l) (@List.map Bool Bool id (eout (f x))))) _
      rw [List.map_id, List.map_id, input, output]
      exact run x }⟩

private def counter (p : List Bool × ℕ) : List Bool :=
  encodeBitsWithEnd p.1 ++ List.replicate p.2 false

private lemma seed (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime id counter (fun x : List Bool => (x, 1 + c))) := by
  apply machine_poly c .raw (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
  intro x
  have read := raw_run c x []
  rw [List.append_nil] at read
  have write := write_run c x.reverse (false :: List.replicate (1+c) false)
  rw [List.reverse_reverse, pack, List.length_reverse] at write
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, id_eq]
  rw [show 2 * x.length + 2 = x.length + 1 + (x.length + 1) by omega]
  exact chain read write

private lemma counter_bounds (x : List Bool) (m : ℕ) :
    x.length ≤ (counter (x,m)).length ∧ m ≤ (counter (x,m)).length := by
  have len : (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
    induction x with
    | nil => rfl
    | cons b x ih => simp only [encodeBitsWithEnd, List.length_cons, ih]; omega
  simp only [counter, List.length_append, List.length_replicate, len]
  omega

/-- For an input of encoded length N, both the number of passes and the
length of a pass are bounded by linear functions of N. -/
private lemma multiply (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime counter counter
      (fun p => (p.1, p.2 * p.1.length + c))) := by
  open Polynomial in
    apply machine_poly c .decode (X + C 1 + X * (C 2 * X + C 3) + (X + C 2))
  rintro ⟨x,m⟩
  have read := decode_run c x [] (List.replicate m false)
  rw [List.append_nil] at read
  have prod := multiply_run c m x.reverse []
  rw [List.length_reverse, List.append_nil] at prod
  have finish := finish_run c (m * x.length) x.reverse
  rw [List.reverse_reverse, List.length_reverse] at finish
  have run := chain (chain read prod) finish
  refine evalsToInTime_mono run ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  obtain ⟨hx,hm⟩ := counter_bounds x m
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hx 1)
    (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hx) 3)))
    (Nat.add_le_add_right hx 2)

/-- Zero exponent includes the empty input. For positive exponents the
previous counter is built with offset zero. -/
private lemma power (k c : ℕ) :
    Nonempty (TM2ComputableInPolyTime id counter
      (fun x : List Bool => (x, x.length ^ k + c))) := by
  induction k generalizing c with
  | zero => simpa only [pow_zero] using seed c
  | succ k ih =>
    obtain ⟨a⟩ := ih 0
    obtain ⟨b⟩ := multiply c
    simp only [pow_succ]
    exact tm2_comp_bool a b

private lemma drop_tag :
    Nonempty (TM2ComputableInPolyTime id id (List.tail : List Bool → List Bool)) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (), m := fun _ => .pop () (fun _ _ => ()) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun x =>
      { steps := 1, evals_in_steps := by
          change tm.step (initList tm (List.map id x)) =
            some (haltList tm (List.map id x.tail))
          rw [List.map_id, List.map_id]
          unfold initList haltList
          simp only [FinTM2.step, TM2.step, TM2.stepAux, tm]
          congr 2
        steps_le_m := by simp } }⟩

private lemma prepare (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime id encodeBitPair
      (fun x : List Bool => (x, List.replicate (x.length ^ k + k) false))) := by
  obtain ⟨a⟩ := power k k
  exact ⟨{ tm := a.tm, inputAlphabet := a.inputAlphabet, outputAlphabet := a.outputAlphabet,
           time := a.time, outputsFun := a.outputsFun }⟩

end OMA.UnaryBudget

open OMA.UnaryBudget

theorem OMA.solution : OMA.R_opg_p_vs_np_R10.H3 := by
  rintro k g ⟨solver⟩
  obtain ⟨input⟩ := prepare k
  obtain ⟨result⟩ := tm2_comp_bool input solver
  obtain ⟨tail⟩ := drop_tag
  exact tm2_comp_bool result tail
