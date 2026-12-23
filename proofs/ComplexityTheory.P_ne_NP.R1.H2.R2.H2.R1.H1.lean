import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

namespace Nae3SatTo3Sat

open ComplexityTheory Computability StateTransition Turing BitstringEncoding

/-! ## Section 1: Polynomial-time composition for `Bool`-encoded `TM2ComputableInPolyTime` -/

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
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

private def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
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
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def tmOutputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

private lemma output_length_le_tmOutputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (tmOutputPoly h).eval (eα a).length := by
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
  simp only [tmOutputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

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
  funext x
  cases x with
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
  funext x
  cases x with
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
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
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
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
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
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [Function.iterate_zero_apply] at h; cases h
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
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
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
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [Function.iterate_zero_apply] at h; cases h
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
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

private instance (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (CompStack K₁ K₂) :=
  Fintype.ofEquiv (Unit ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl () => .scratch
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .scratch => .inl ()
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CompLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .rev1
        | .inl 1 => .rev2
        | .inl 2 => .done
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .rev1 => .inl 0
        | .rev2 => .inl 1
        | .done => .inl 2
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private theorem isPolyTime_comp_bool {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  rcases hf with ⟨h1⟩
  rcases hg with ⟨h2⟩
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  have : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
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
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkCompStk_left]
          congr 1; funext k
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
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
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
    intro xs
    induction xs with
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
          congr 1; congr 1
          erw [update_mkCompStk_scratch]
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
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * tmOutputPoly h1 + Polynomial.C 3 + h2.time.comp (tmOutputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (bitEncode a).length
      let y := bitEncode (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (bitEncode a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)))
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
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (tmOutputPoly h1).eval n := output_length_le_tmOutputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (tmOutputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-! ## Section 2: Unary 3-SAT & NAE-3SAT definitions and bit-level reduction `naeReduce` -/

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def satUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def satLit : List Bool → Option (Lit × List Bool)
  | [] => none
  | p :: rest => (satUnary rest).map (fun a => ((p, a.1), a.2))

private def satClause : List Bool → Option (Clause × List Bool) := fun bits => do
  let (a, rest) ← satLit bits
  let (b, rest) ← satLit rest
  let (c, rest) ← satLit rest
  some ((a, b, c), rest)

private def satFormula : ℕ → List Bool → Option (List Clause) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ previous bits => if bits.isEmpty then some [] else do
      let (c, rest) ← satClause bits
      let cs ← previous rest
      some (c :: cs))

private def satValue (w : List Bool) (l : Lit) : Bool :=
  w[l.2]?.getD false == l.1

private def R_3SAT (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) &&
    match satFormula p.1.length p.1 with
    | none => false
    | some cs =>
      let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
      cs.all (fun c => decide (c.1.2 < p.1.length + 1) &&
        decide (c.2.1.2 < p.1.length + 1) && decide (c.2.2.2 < p.1.length + 1)) &&
        cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)

private noncomputable def L_3SAT (x : List Bool) : Bool :=
  @decide (∃ w : List Bool, w.length = x.length + 1 ∧ R_3SAT (x, w) = true)
    (Classical.propDecidable _)

private def R_NAE3SAT (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) &&
    match satFormula p.1.length p.1 with
    | none => false
    | some cs =>
      let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
      cs.all (fun c => decide (c.1.2 < p.1.length + 1) &&
        decide (c.2.1.2 < p.1.length + 1) && decide (c.2.2.2 < p.1.length + 1)) &&
        cs.all (fun c => (value c.1 || value c.2.1 || value c.2.2) &&
          (!(value c.1) || !(value c.2.1) || !(value c.2.2)))

private noncomputable def L_NAE3SAT (x : List Bool) : Bool :=
  @decide (∃ w : List Bool, w.length = x.length + 1 ∧ R_NAE3SAT (x, w) = true)
    (Classical.propDecidable _)

private def negClause (c : Clause) : Clause :=
  ((!c.1.1, c.1.2), (!c.2.1.1, c.2.1.2), (!c.2.2.1, c.2.2.2))

private def splitUnary : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([false], rest)
  | true :: rest => (splitUnary rest).map fun p => (true :: p.1, p.2)

private def splitLit : List Bool → Option (List Bool × List Bool × List Bool)
  | [] => none
  | p :: rest => (splitUnary rest).map fun u => (p :: u.1, (!p) :: u.1, u.2)

private def splitClause (bits : List Bool) : Option (List Bool × List Bool × List Bool) := do
  let (o1, f1, r1) ← splitLit bits
  let (o2, f2, r2) ← splitLit r1
  let (o3, f3, r3) ← splitLit r2
  some (o1 ++ o2 ++ o3, f1 ++ f2 ++ f3, r3)

private def naeReduceAux : ℕ → List Bool → Option (List Bool)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bits => do
      let (o, f, rest) ← splitClause bits
      let tail ← naeReduceAux fuel rest
      some (o ++ f ++ tail)

private def unsat3Bitstring : List Bool :=
  [true, false, true, false, true, false, false, false, false, false, false, false]

private def naeReduce (x : List Bool) : List Bool :=
  (naeReduceAux x.length x).getD unsat3Bitstring

/-! ## Section 3: Parser & Semantic Correctness (`L_NAE3SAT x = L_3SAT (naeReduce x)`) -/

private lemma satUnary_length {bits rest : List Bool} {v : ℕ}
    (h : satUnary bits = some (v, rest)) : rest.length + v + 1 = bits.length := by
  induction bits generalizing v rest with
  | nil => simp [satUnary] at h
  | cons b t ih =>
      cases b with
      | false =>
          simp [satUnary] at h
          rcases h with ⟨rfl, rfl⟩; simp
      | true =>
          simp only [satUnary, cond_true, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨v', rest'⟩, h', hpair⟩
          injection hpair with hv hr; subst hv hr
          have := ih h'; simp; omega

private lemma satLit_length {bits rest : List Bool} {l : Lit}
    (h : satLit bits = some (l, rest)) : rest.length + l.2 + 2 = bits.length := by
  cases bits with
  | nil => simp [satLit] at h
  | cons p t =>
      simp only [satLit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v, rest'⟩, hv, hpair⟩
      injection hpair with hl hr; subst hl hr
      have := satUnary_length hv; simp; omega

private lemma satClause_length {bits rest : List Bool} {c : Clause}
    (h : satClause bits = some (c, rest)) : rest.length + 6 ≤ bits.length := by
  simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨⟨a, r1⟩, ha, ⟨b, r2⟩, hb, ⟨d, r3⟩, hd, hpair⟩
  dsimp only at hb hd hpair
  injection hpair with hc hr; subst hc hr
  have h1 := satLit_length ha
  have h2 := satLit_length hb
  have h3 := satLit_length hd
  omega

private lemma satClause_bounds {bits rest : List Bool} {c : Clause}
    (h : satClause bits = some (c, rest)) :
    c.1.2 < bits.length ∧ c.2.1.2 < bits.length ∧ c.2.2.2 < bits.length := by
  simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨⟨a, r1⟩, ha, ⟨b, r2⟩, hb, ⟨d, r3⟩, hd, hpair⟩
  dsimp only at hb hd hpair
  injection hpair with hc hr; subst hc hr
  have h1 := satLit_length ha
  have h2 := satLit_length hb
  have h3 := satLit_length hd
  dsimp only
  omega

private lemma satFormula_succ_cons (k : ℕ) (b : Bool) (t : List Bool) :
    satFormula (k + 1) (b :: t) =
      (satClause (b :: t)).bind (fun cr => (satFormula k cr.2).map (cr.1 :: ·)) := by
  change (if (b :: t).isEmpty then some [] else
    (satClause (b :: t)).bind fun cr => (satFormula k cr.2).bind fun cs => some (cr.1 :: cs)) = _
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases satClause (b :: t) with
  | none => rfl
  | some cr =>
      simp only [Option.bind_some]
      cases satFormula k cr.2 <;> rfl

private lemma satFormula_fuel_eq {f1 f2 : ℕ} {bits : List Bool}
    (hf1 : bits.length ≤ f1) (hf2 : bits.length ≤ f2) :
    satFormula f1 bits = satFormula f2 bits := by
  induction f1 generalizing f2 bits with
  | zero =>
      have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf1)
      subst hnil; cases f2 <;> rfl
  | succ f1 ih =>
      cases bits with
      | nil => cases f2 <;> rfl
      | cons b t =>
          cases f2 with
          | zero => simp at hf2
          | succ f2 =>
              rw [satFormula_succ_cons, satFormula_succ_cons]
              cases hc : satClause (b :: t) with
              | none => rfl
              | some cr =>
                  rcases cr with ⟨c, rest⟩
                  have hlen := satClause_length hc
                  have h1 : rest.length ≤ f1 := by simp only [List.length_cons] at hf1 hlen; omega
                  have h2 : rest.length ≤ f2 := by simp only [List.length_cons] at hf2 hlen; omega
                  simp only [Option.bind_some, ih h1 h2]

private lemma satFormula_bounds {fuel : ℕ} {bits : List Bool} {cs : List Clause}
    (h : satFormula fuel bits = some cs) :
    ∀ c ∈ cs, c.1.2 < bits.length + 1 ∧ c.2.1.2 < bits.length + 1 ∧ c.2.2.2 < bits.length + 1 := by
  induction fuel generalizing bits cs with
  | zero =>
      cases bits with
      | nil => simp [satFormula] at h; subst h; simp
      | cons b t => simp [satFormula] at h
  | succ fuel ih =>
      cases bits with
      | nil => simp [satFormula] at h; subst h; simp
      | cons b t =>
          rw [satFormula_succ_cons] at h
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨c0, rest⟩, hc, cs', hrest, rfl⟩
          dsimp only at hrest
          have hb0 := satClause_bounds hc
          have hlen := satClause_length hc
          intro c hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · omega
          · have hbt := ih hrest c htail
            omega

private lemma satUnary_true (t : List Bool) :
    satUnary (true :: t) = (satUnary t).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma splitUnary_spec (bits : List Bool) :
    (splitUnary bits = none → satUnary bits = none) ∧
    (∀ u rest, splitUnary bits = some (u, rest) →
      u ++ rest = bits ∧ u.length ≥ 1 ∧
      ∃ k, satUnary bits = some (k, rest) ∧ ∀ rest', satUnary (u ++ rest') = some (k, rest')) := by
  induction bits with
  | nil => simp [splitUnary, satUnary]
  | cons b t ih =>
      cases b with
      | false =>
          refine ⟨by simp [splitUnary], ?_⟩
          intro u rest h
          simp only [splitUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, by simp, 0, rfl, fun _ => rfl⟩
      | true =>
          rcases ih with ⟨ih_none, ih_some⟩
          constructor
          · intro h
            simp only [splitUnary, Option.map_eq_none_iff] at h
            rw [satUnary_true, ih_none h]; rfl
          · intro u rest h
            simp only [splitUnary, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨u', rest'⟩, hu', hpair⟩
            injection hpair with hu hr; subst hu hr
            rcases ih_some u' rest' hu' with ⟨happ, hlen, k, hsat, hsat'⟩
            refine ⟨by simp [happ], by simp, k + 1, ?_, ?_⟩
            · rw [satUnary_true, hsat]; rfl
            · intro rest''
              change (satUnary (u' ++ rest'')).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest'')
              rw [hsat']; rfl

private lemma splitLit_spec (bits : List Bool) :
    (splitLit bits = none → satLit bits = none) ∧
    (∀ o f rest, splitLit bits = some (o, f, rest) →
      o ++ rest = bits ∧ f.length = o.length ∧ o.length ≥ 2 ∧
      ∃ l : Lit, satLit bits = some (l, rest) ∧
        ∀ rest', satLit (o ++ rest') = some (l, rest') ∧
          satLit (f ++ rest') = some ((!l.1, l.2), rest')) := by
  cases bits with
  | nil => simp [splitLit, satLit]
  | cons p t =>
      rcases splitUnary_spec t with ⟨hun_none, hun_some⟩
      constructor
      · intro h
        simp only [splitLit, Option.map_eq_none_iff] at h
        simp [satLit, hun_none h]
      · intro o f rest h
        simp only [splitLit, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨u, rest'⟩, hu, hpair⟩
        injection hpair with ho hfr
        injection hfr with hf hr
        subst ho hf hr
        rcases hun_some u rest' hu with ⟨happ, hlen, k, hsat, hsat'⟩
        refine ⟨by simp [happ], by simp, by simp; omega, (p, k), ?_, ?_⟩
        · simp [satLit, hsat]
        · intro rest''
          constructor
          · change (satUnary (u ++ rest'')).map (fun a => ((p, a.1), a.2)) = some ((p, k), rest'')
            rw [hsat']; rfl
          · change (satUnary (u ++ rest'')).map (fun a => ((!p, a.1), a.2)) = some ((!p, k), rest'')
            rw [hsat']; rfl

private lemma splitClause_spec (bits : List Bool) :
    (splitClause bits = none → satClause bits = none) ∧
    (∀ o f rest, splitClause bits = some (o, f, rest) →
      o ++ rest = bits ∧ f.length = o.length ∧ o.length ≥ 6 ∧
      ∃ c : Clause, satClause bits = some (c, rest) ∧
        ∀ rest', satClause (o ++ rest') = some (c, rest') ∧
          satClause (f ++ rest') = some (negClause c, rest')) := by
  constructor
  · intro h
    unfold splitClause at h
    unfold satClause
    cases h1 : splitLit bits with
    | none =>
        rw [(splitLit_spec bits).1 h1]; rfl
    | some p1 =>
        rcases p1 with ⟨o1, f1, r1⟩
        rcases (splitLit_spec bits).2 o1 f1 r1 h1 with ⟨_, _, _, l1, hsl1, _⟩
        rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
        rw [hsl1]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases h2 : splitLit r1 with
        | none =>
            rw [(splitLit_spec r1).1 h2]; rfl
        | some p2 =>
            rcases p2 with ⟨o2, f2, r2⟩
            rcases (splitLit_spec r1).2 o2 f2 r2 h2 with ⟨_, _, _, l2, hsl2, _⟩
            rw [h2] at h; simp only [Option.bind_some] at h
            rw [hsl2]; simp only [Option.bind_some]
            cases h3 : splitLit r2 with
            | none =>
                rw [(splitLit_spec r2).1 h3]; rfl
            | some p3 =>
                rcases p3 with ⟨o3, f3, r3⟩
                rw [h3] at h; simp at h
  · intro o f rest h
    simp only [splitClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨⟨o1, f1, r1⟩, h1, ⟨o2, f2, r2⟩, h2, ⟨o3, f3, r3⟩, h3, hpair⟩
    dsimp only at h2 h3 hpair
    injection hpair with ho hfr
    injection hfr with hf hr
    subst ho hf hr
    rcases (splitLit_spec bits).2 o1 f1 r1 h1 with ⟨ha1, hl1, hg1, l1, hsl1, hsp1⟩
    rcases (splitLit_spec r1).2 o2 f2 r2 h2 with ⟨ha2, hl2, hg2, l2, hsl2, hsp2⟩
    rcases (splitLit_spec r2).2 o3 f3 r3 h3 with ⟨ha3, hl3, hg3, l3, hsl3, hsp3⟩
    refine ⟨?_, ?_, ?_, (l1, l2, l3), ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc, ha3, ha2, ha1]
    · simp [hl1, hl2, hl3]
    · simp; omega
    · simp [satClause, hsl1, hsl2, hsl3]
    · intro rest'
      constructor
      · simp only [satClause, Option.bind_eq_bind, List.append_assoc]
        rw [(hsp1 (o2 ++ (o3 ++ rest'))).1]; simp only [Option.bind_some]
        rw [(hsp2 (o3 ++ rest')).1]; simp only [Option.bind_some]
        rw [(hsp3 rest').1]; rfl
      · simp only [satClause, negClause, Option.bind_eq_bind, List.append_assoc]
        rw [(hsp1 (f2 ++ (f3 ++ rest'))).2]; simp only [Option.bind_some]
        rw [(hsp2 (f3 ++ rest')).2]; simp only [Option.bind_some]
        rw [(hsp3 rest').2]; rfl

private lemma naeReduceAux_spec (fuel : ℕ) (bits : List Bool) (hfuel : bits.length ≤ fuel) :
    (naeReduceAux fuel bits = none → satFormula fuel bits = none) ∧
    (∀ y, naeReduceAux fuel bits = some y →
      y.length = 2 * bits.length ∧
      ∃ cs, satFormula fuel bits = some cs ∧
        satFormula y.length y = some (cs.flatMap fun c => [c, negClause c])) := by
  induction fuel generalizing bits with
  | zero =>
      have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
      subst hnil
      exact ⟨by simp [naeReduceAux], fun y hy => by
        simp only [naeReduceAux, Option.some.injEq] at hy
        subst hy
        exact ⟨rfl, [], rfl, rfl⟩⟩
  | succ fuel ih =>
      cases bits with
      | nil =>
          exact ⟨by simp [naeReduceAux], fun y hy => by
            simp only [naeReduceAux, Option.some.injEq] at hy
            subst hy
            exact ⟨rfl, [], rfl, rfl⟩⟩
      | cons b t =>
          constructor
          · intro h
            rw [satFormula_succ_cons]
            unfold naeReduceAux at h
            cases hc : splitClause (b :: t) with
            | none =>
                rw [(splitClause_spec (b :: t)).1 hc]; rfl
            | some p =>
                rcases p with ⟨o, f, rest⟩
                rcases (splitClause_spec (b :: t)).2 o f rest hc with ⟨happ, _, hge, c, hsc, _⟩
                rw [hc] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
                rw [hsc]; simp only [Option.bind_some]
                have hrlen : rest.length ≤ fuel := by
                  have := congrArg List.length happ; simp at this hfuel; omega
                cases hrec : naeReduceAux fuel rest with
                | none =>
                    rw [(ih rest hrlen).1 hrec]; rfl
                | some y' =>
                    rw [hrec] at h; simp at h
          · intro y hy
            simp only [naeReduceAux, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq] at hy
            rcases hy with ⟨⟨o, f, rest⟩, hc, y', hy', rfl⟩
            rcases (splitClause_spec (b :: t)).2 o f rest hc with ⟨happ, hflen, hge, c, hsc, hsp⟩
            have hblen : o.length + rest.length = t.length + 1 := by
              have := congrArg List.length happ; simp at this; omega
            have hrlen : rest.length ≤ fuel := by simp at hfuel; omega
            rcases (ih rest hrlen).2 y' hy' with ⟨hylen, cs, hsform, hysat⟩
            have htot : (o ++ f ++ y').length = 2 * (b :: t).length := by
              simp [hflen, hylen]; omega
            refine ⟨htot, c :: cs, ?_, ?_⟩
            · rw [satFormula_succ_cons, hsc]; simp [hsform]
            · have hne_o : o ≠ [] := by intro h; rw [h] at hge; simp at hge
              have hne_f : f ≠ [] := by intro h; rw [h] at hflen; simp at hflen; omega
              rcases List.exists_cons_of_ne_nil hne_o with ⟨o0, os, ho_eq⟩
              rcases List.exists_cons_of_ne_nil hne_f with ⟨f0, fs, hf_eq⟩
              have hge2 : 2 ≤ (o ++ f ++ y').length := by simp; omega
              obtain ⟨m, hm⟩ : ∃ m, (o ++ f ++ y').length = m + 2 := ⟨(o ++ f ++ y').length - 2, by omega⟩
              rw [hm]
              have hstep1 : satFormula (m + 2) (o ++ (f ++ y')) =
                  (satFormula (m + 1) (f ++ y')).map (c :: ·) := by
                rw [ho_eq, List.cons_append, satFormula_succ_cons, ← List.cons_append, ← ho_eq,
                  (hsp (f ++ y')).1]; rfl
              have hstep2 : satFormula (m + 1) (f ++ y') =
                  (satFormula m y').map (negClause c :: ·) := by
                rw [hf_eq, List.cons_append, satFormula_succ_cons, ← List.cons_append, ← hf_eq,
                  (hsp y').2]; rfl
              rw [List.append_assoc, hstep1, hstep2]
              have hyle : y'.length ≤ m := by simp at hm; omega
              rw [satFormula_fuel_eq hyle le_rfl, hysat]
              rfl

private lemma L_3SAT_unsat3Bitstring : L_3SAT unsat3Bitstring = false := by
  simp only [L_3SAT, decide_eq_false_iff_not, not_exists, not_and]
  intro w hw hR
  have hform : satFormula unsat3Bitstring.length unsat3Bitstring =
      some [((true, 0), (true, 0), (true, 0)), ((false, 0), (false, 0), (false, 0))] := rfl
  simp only [R_3SAT, hform, hw, decide_true, Bool.true_and, List.all_cons, List.all_nil,
    Bool.and_true] at hR
  cases hb : w[0]?.getD false <;> simp [hb] at hR

private lemma satValue_neg (w : List Bool) (l : Lit) :
    satValue w (!l.1, l.2) = !(satValue w l) := by
  simp only [satValue]
  cases w[l.2]?.getD false <;> cases l.1 <;> rfl

private lemma list_all_flatMap_pair {α : Type*} (cs : List α) (f : α → α) (p : α → Bool) :
    (cs.flatMap fun c => [c, f c]).all p = cs.all fun c => p c && p (f c) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.all_cons, ih,
        Bool.and_assoc]

private lemma L_NAE3SAT_eq_L_3SAT_naeReduce (x : List Bool) :
    L_NAE3SAT x = L_3SAT (naeReduce x) := by
  rcases naeReduceAux_spec x.length x le_rfl with ⟨hnone, hsome⟩
  cases hred : naeReduceAux x.length x with
  | none =>
      have hsat : satFormula x.length x = none := hnone hred
      have hL1 : L_NAE3SAT x = false := by
        simp only [L_NAE3SAT, R_NAE3SAT, hsat, Bool.and_false, Bool.false_eq_true, and_false,
          exists_false, decide_false]
      have hred_eq : naeReduce x = unsat3Bitstring := by simp [naeReduce, hred]
      rw [hL1, hred_eq, L_3SAT_unsat3Bitstring]
  | some y =>
      rcases hsome y hred with ⟨hylen, cs, hsat, hysat⟩
      have hred_eq : naeReduce x = y := by simp [naeReduce, hred]
      rw [hred_eq]
      have hbounds := satFormula_bounds hsat
      apply Bool.eq_iff_iff.mpr
      simp only [L_NAE3SAT, L_3SAT, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw, hR⟩
        refine ⟨w ++ List.replicate (y.length - x.length) false, ?_, ?_⟩
        · simp [hw]; omega
        · simp only [R_NAE3SAT, hsat, hw, decide_true, Bool.true_and, Bool.and_eq_true,
            List.all_eq_true] at hR
          simp only [R_3SAT, hysat, List.length_append, List.length_replicate, hw,
            show x.length + 1 + (y.length - x.length) = y.length + 1 by omega,
            decide_true, Bool.true_and, Bool.and_eq_true, list_all_flatMap_pair,
            List.all_eq_true]
          constructor
          · intro c hc
            have hb := hbounds c hc
            have h1 : c.1.2 < y.length + 1 := by omega
            have h2 : c.2.1.2 < y.length + 1 := by omega
            have h3 : c.2.2.2 < y.length + 1 := by omega
            simp [negClause, h1, h2, h3]
          · intro c hc
            have hb := hbounds c hc
            have hval : ∀ l : Lit, l.2 < x.length + 1 →
                ((w ++ List.replicate (y.length - x.length) false)[l.2]?.getD false == l.1) =
                (w[l.2]?.getD false == l.1) := by
              intro l hl
              rw [List.getElem?_append_left (by omega)]
            have hsatc := hR.2 c hc
            simp only [negClause, Bool.or_eq_true] at hsatc ⊢
            rw [hval c.1 hb.1, hval c.2.1 hb.2.1, hval c.2.2 hb.2.2,
              hval (!c.1.1, c.1.2) hb.1, hval (!c.2.1.1, c.2.1.2) hb.2.1,
              hval (!c.2.2.1, c.2.2.2) hb.2.2]
            have hn1 : (w[c.1.2]?.getD false == !c.1.1) = !(w[c.1.2]?.getD false == c.1.1) :=
              satValue_neg w c.1
            have hn2 : (w[c.2.1.2]?.getD false == !c.2.1.1) = !(w[c.2.1.2]?.getD false == c.2.1.1) :=
              satValue_neg w c.2.1
            have hn3 : (w[c.2.2.2]?.getD false == !c.2.2.1) = !(w[c.2.2.2]?.getD false == c.2.2.1) :=
              satValue_neg w c.2.2
            rw [hn1, hn2, hn3]
            exact hsatc
      · rintro ⟨w', hw', hR'⟩
        refine ⟨w'.take (x.length + 1), ?_, ?_⟩
        · simp [hw']; omega
        · simp only [R_3SAT, hysat, hw', decide_true, Bool.true_and, Bool.and_eq_true,
            list_all_flatMap_pair, List.all_eq_true] at hR'
          simp only [R_NAE3SAT, hsat, List.length_take, hw',
            show min (x.length + 1) (y.length + 1) = x.length + 1 by omega,
            decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
          constructor
          · intro c hc
            have hb := hbounds c hc
            simp only [decide_eq_true_eq]
            exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩
          · intro c hc
            have hb := hbounds c hc
            have hval : ∀ l : Lit, l.2 < x.length + 1 →
                ((w'.take (x.length + 1))[l.2]?.getD false == l.1) =
                (w'[l.2]?.getD false == l.1) := by
              intro l hl
              rw [List.getElem?_take_of_lt hl]
            have hsatc := hR'.2 c hc
            simp only [negClause, Bool.or_eq_true] at hsatc ⊢
            rw [hval c.1 hb.1, hval c.2.1 hb.2.1, hval c.2.2 hb.2.2]
            have hn1 : (w'[c.1.2]?.getD false == !c.1.1) = !(w'[c.1.2]?.getD false == c.1.1) :=
              satValue_neg w' c.1
            have hn2 : (w'[c.2.1.2]?.getD false == !c.2.1.1) = !(w'[c.2.1.2]?.getD false == c.2.1.1) :=
              satValue_neg w' c.2.1
            have hn3 : (w'[c.2.2.2]?.getD false == !c.2.2.1) = !(w'[c.2.2.2]?.getD false == c.2.2.1) :=
              satValue_neg w' c.2.2
            rw [hn1, hn2, hn3] at hsatc
            exact hsatc

/-! ## Section 4: Linear-Time `FinTM2` Computing `naeReduce` -/

private inductive NaeStack
  | inp
  | out
  | revOut
  | flipBuf
  | tmpBuf
  deriving DecidableEq

private instance : Fintype NaeStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | 0 => .inp
        | 1 => .out
        | 2 => .revOut
        | 3 => .flipBuf
        | 4 => .tmpBuf
      invFun := fun
        | .inp => 0
        | .out => 1
        | .revOut => 2
        | .flipBuf => 3
        | .tmpBuf => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private inductive NaeLabel
  | pol0 | un0 | pol1 | un1 | pol2 | un2
  | revFlip | pushFlip
  | drainFlip | drainRev | loadUnsat | emitOut
  deriving DecidableEq

private instance : Fintype NaeLabel :=
  Fintype.ofEquiv (Fin 12)
    { toFun := fun
        | 0 => .pol0 | 1 => .un0 | 2 => .pol1 | 3 => .un1 | 4 => .pol2 | 5 => .un2
        | 6 => .revFlip | 7 => .pushFlip
        | 8 => .drainFlip | 9 => .drainRev | 10 => .loadUnsat | 11 => .emitOut
      invFun := fun
        | .pol0 => 0 | .un0 => 1 | .pol1 => 2 | .un1 => 3 | .pol2 => 4 | .un2 => 5
        | .revFlip => 6 | .pushFlip => 7
        | .drainFlip => 8 | .drainRev => 9 | .loadUnsat => 10 | .emitOut => 11
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private abbrev NaeStmt := TM2.Stmt (fun _ : NaeStack => Bool) NaeLabel (Option Bool)

private def pushBits (k : NaeStack) : List Bool → NaeStmt → NaeStmt
  | [], q => q
  | b :: bs, q => .push k (fun _ => b) (pushBits k bs q)

private def polStmt (eofLbl nextLbl : NaeLabel) : NaeStmt :=
  .pop .inp (fun _ o => o)
    (.branch (fun s => s.isSome)
      (.pop .inp (fun _ o => o)
        (.pop .inp (fun s _ => s)
          (.push .revOut (fun s => s.getD false)
            (.push .flipBuf (fun s => !(s.getD false))
              (.load (fun _ => none) (.goto fun _ => nextLbl))))))
      (.load (fun _ => none) (.goto fun _ => eofLbl)))

private def unStmt (selfLbl nextLbl : NaeLabel) : NaeStmt :=
  .pop .inp (fun _ o => o)
    (.branch (fun s => s.isSome)
      (.pop .inp (fun _ o => o)
        (.pop .inp (fun s _ => s)
          (.push .revOut (fun s => s.getD false)
            (.push .flipBuf (fun s => s.getD false)
              (.branch (fun s => s.getD false)
                (.load (fun _ => none) (.goto fun _ => selfLbl))
                (.load (fun _ => none) (.goto fun _ => nextLbl)))))))
      (.load (fun _ => none) (.goto fun _ => .drainFlip)))

private def naeProg : NaeLabel → NaeStmt
  | .pol0 => polStmt .emitOut .un0
  | .un0 => unStmt .un0 .pol1
  | .pol1 => polStmt .drainFlip .un1
  | .un1 => unStmt .un1 .pol2
  | .pol2 => polStmt .drainFlip .un2
  | .un2 => unStmt .un2 .revFlip
  | .revFlip =>
      .pop .flipBuf (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .tmpBuf (fun s => s.getD false)
            (.load (fun _ => none) (.goto fun _ => .revFlip)))
          (.load (fun _ => none) (.goto fun _ => .pushFlip)))
  | .pushFlip =>
      .pop .tmpBuf (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .revOut (fun s => s.getD false)
            (.load (fun _ => none) (.goto fun _ => .pushFlip)))
          (.load (fun _ => none) (.goto fun _ => .pol0)))
  | .drainFlip =>
      .pop .flipBuf (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.load (fun _ => none) (.goto fun _ => .drainFlip))
          (.load (fun _ => none) (.goto fun _ => .drainRev)))
  | .drainRev =>
      .pop .revOut (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.load (fun _ => none) (.goto fun _ => .drainRev))
          (.load (fun _ => none) (.goto fun _ => .loadUnsat)))
  | .loadUnsat =>
      pushBits .revOut unsat3Bitstring (.goto fun _ => .emitOut)
  | .emitOut =>
      .pop .revOut (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .out (fun _ => false)
            (.push .out (fun s => s.getD false)
              (.push .out (fun _ => true)
                (.load (fun _ => none) (.goto fun _ => .emitOut)))))
          .halt)

private def naeTM : FinTM2 where
  K := NaeStack
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := NaeLabel
  main := .pol0
  σ := Option Bool
  initialState := none
  m := naeProg

private abbrev NaeCfg := TM2.Cfg (fun _ : NaeStack => Bool) NaeLabel (Option Bool)

private def mkNaeStk (inp out revOut flipBuf tmpBuf : List Bool) :
    ∀ _ : NaeStack, List Bool
  | .inp => inp
  | .out => out
  | .revOut => revOut
  | .flipBuf => flipBuf
  | .tmpBuf => tmpBuf

private def mkNaeCfg (l : Option NaeLabel) (inp out revOut flipBuf tmpBuf : List Bool) :
    NaeCfg :=
  ⟨l, none, mkNaeStk inp out revOut flipBuf tmpBuf⟩

private lemma mkNaeStk_inp (i o r f t : List Bool) : mkNaeStk i o r f t .inp = i := rfl
private lemma mkNaeStk_out (i o r f t : List Bool) : mkNaeStk i o r f t .out = o := rfl
private lemma mkNaeStk_revOut (i o r f t : List Bool) : mkNaeStk i o r f t .revOut = r := rfl
private lemma mkNaeStk_flipBuf (i o r f t : List Bool) : mkNaeStk i o r f t .flipBuf = f := rfl
private lemma mkNaeStk_tmpBuf (i o r f t : List Bool) : mkNaeStk i o r f t .tmpBuf = t := rfl

private lemma update_mkNaeStk_inp (i i' o r f t : List Bool) :
    Function.update (mkNaeStk i o r f t) .inp i' = mkNaeStk i' o r f t := by
  funext k; cases k <;> rfl

private lemma update_mkNaeStk_out (i o o' r f t : List Bool) :
    Function.update (mkNaeStk i o r f t) .out o' = mkNaeStk i o' r f t := by
  funext k; cases k <;> rfl

private lemma update_mkNaeStk_revOut (i o r r' f t : List Bool) :
    Function.update (mkNaeStk i o r f t) .revOut r' = mkNaeStk i o r' f t := by
  funext k; cases k <;> rfl

private lemma update_mkNaeStk_flipBuf (i o r f f' t : List Bool) :
    Function.update (mkNaeStk i o r f t) .flipBuf f' = mkNaeStk i o r f' t := by
  funext k; cases k <;> rfl

private lemma update_mkNaeStk_tmpBuf (i o r f t t' : List Bool) :
    Function.update (mkNaeStk i o r f t) .tmpBuf t' = mkNaeStk i o r f t' := by
  funext k; cases k <;> rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
      rw [List.cons_append, bitEncode_list_cons, bitEncode_list_cons, ih, List.cons_append,
        List.cons_append, List.cons_append]

private lemma bitEncode_list_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp [ih]; omega

private lemma step_pol_cons {lbl eofLbl nextLbl : NaeLabel}
    (hm : naeProg lbl = polStmt eofLbl nextLbl) (b : Bool) (rest o r f t : List Bool) :
    naeTM.step (mkNaeCfg (some lbl) (bitEncode (b :: rest)) o r f t) =
      some (mkNaeCfg (some nextLbl) (bitEncode rest) o (b :: r) ((!b) :: f) t) := by
  change some (TM2.stepAux (naeProg lbl) none (mkNaeStk (bitEncode (b :: rest)) o r f t)) = _
  rw [hm, bitEncode_list_cons]
  simp only [polStmt, TM2.stepAux, mkNaeStk_inp, mkNaeStk_revOut, mkNaeStk_flipBuf,
    update_mkNaeStk_inp, update_mkNaeStk_revOut, update_mkNaeStk_flipBuf,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rfl

private lemma step_pol_nil {lbl eofLbl nextLbl : NaeLabel}
    (hm : naeProg lbl = polStmt eofLbl nextLbl) (o r f t : List Bool) :
    naeTM.step (mkNaeCfg (some lbl) [] o r f t) =
      some (mkNaeCfg (some eofLbl) [] o r f t) := by
  change some (TM2.stepAux (naeProg lbl) none (mkNaeStk [] o r f t)) = _
  rw [hm]
  simp only [polStmt, TM2.stepAux, mkNaeStk_inp, update_mkNaeStk_inp,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rfl

private lemma step_un_true {lbl nextLbl : NaeLabel}
    (hm : naeProg lbl = unStmt lbl nextLbl) (rest o r f t : List Bool) :
    naeTM.step (mkNaeCfg (some lbl) (bitEncode (true :: rest)) o r f t) =
      some (mkNaeCfg (some lbl) (bitEncode rest) o (true :: r) (true :: f) t) := by
  change some (TM2.stepAux (naeProg lbl) none (mkNaeStk (bitEncode (true :: rest)) o r f t)) = _
  rw [hm, bitEncode_list_cons]
  simp only [unStmt, TM2.stepAux, mkNaeStk_inp, mkNaeStk_revOut, mkNaeStk_flipBuf,
    update_mkNaeStk_inp, update_mkNaeStk_revOut, update_mkNaeStk_flipBuf,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rfl

private lemma step_un_false {lbl nextLbl : NaeLabel}
    (hm : naeProg lbl = unStmt lbl nextLbl) (rest o r f t : List Bool) :
    naeTM.step (mkNaeCfg (some lbl) (bitEncode (false :: rest)) o r f t) =
      some (mkNaeCfg (some nextLbl) (bitEncode rest) o (false :: r) (false :: f) t) := by
  change some (TM2.stepAux (naeProg lbl) none (mkNaeStk (bitEncode (false :: rest)) o r f t)) = _
  rw [hm, bitEncode_list_cons]
  simp only [unStmt, TM2.stepAux, mkNaeStk_inp, mkNaeStk_revOut, mkNaeStk_flipBuf,
    update_mkNaeStk_inp, update_mkNaeStk_revOut, update_mkNaeStk_flipBuf,
    List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, cond_false, Option.getD_some]
  rfl

private lemma step_un_nil {lbl nextLbl : NaeLabel}
    (hm : naeProg lbl = unStmt lbl nextLbl) (o r f t : List Bool) :
    naeTM.step (mkNaeCfg (some lbl) [] o r f t) =
      some (mkNaeCfg (some .drainFlip) [] o r f t) := by
  change some (TM2.stepAux (naeProg lbl) none (mkNaeStk [] o r f t)) = _
  rw [hm]
  simp only [unStmt, TM2.stepAux, mkNaeStk_inp, update_mkNaeStk_inp,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rfl

private def evals_revFlip (i o r : List Bool) :
    ∀ (f t : List Bool),
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .revFlip) i o r f t)
        (some (mkNaeCfg (some .pushFlip) i o r [] (f.reverse ++ t)))
        (f.length + 1)
  | [], t =>
      evalsToInTime_step
        (by
          change some (TM2.stepAux (naeProg .revFlip) none (mkNaeStk i o r [] t)) = _
          simp only [naeProg, TM2.stepAux, mkNaeStk_flipBuf, update_mkNaeStk_flipBuf,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl)
        (EvalsToInTime.refl _ _)
  | b :: bs, t => by
      have hstep : naeTM.step (mkNaeCfg (some .revFlip) i o r (b :: bs) t) =
          some (mkNaeCfg (some .revFlip) i o r bs (b :: t)) := by
        change some (TM2.stepAux (naeProg .revFlip) none (mkNaeStk i o r (b :: bs) t)) = _
        simp only [naeProg, TM2.stepAux, mkNaeStk_flipBuf, mkNaeStk_tmpBuf,
          update_mkNaeStk_flipBuf, update_mkNaeStk_tmpBuf,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
        rfl
      have hrest := evals_revFlip i o r bs (b :: t)
      have heq : bs.reverse ++ b :: t = (b :: bs).reverse ++ t := by simp
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private def evals_pushFlip (i o : List Bool) :
    ∀ (t r : List Bool),
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .pushFlip) i o r [] t)
        (some (mkNaeCfg (some .pol0) i o (t.reverse ++ r) [] []))
        (t.length + 1)
  | [], r =>
      evalsToInTime_step
        (by
          change some (TM2.stepAux (naeProg .pushFlip) none (mkNaeStk i o r [] [])) = _
          simp only [naeProg, TM2.stepAux, mkNaeStk_tmpBuf, update_mkNaeStk_tmpBuf,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl)
        (EvalsToInTime.refl _ _)
  | b :: bs, r => by
      have hstep : naeTM.step (mkNaeCfg (some .pushFlip) i o r [] (b :: bs)) =
          some (mkNaeCfg (some .pushFlip) i o (b :: r) [] bs) := by
        change some (TM2.stepAux (naeProg .pushFlip) none (mkNaeStk i o r [] (b :: bs))) = _
        simp only [naeProg, TM2.stepAux, mkNaeStk_tmpBuf, mkNaeStk_revOut,
          update_mkNaeStk_tmpBuf, update_mkNaeStk_revOut,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
        rfl
      have hrest := evals_pushFlip i o bs (b :: r)
      have heq : bs.reverse ++ b :: r = (b :: bs).reverse ++ r := by simp
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private def evals_drainFlip (r : List Bool) :
    ∀ (f : List Bool),
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .drainFlip) [] [] r f [])
        (some (mkNaeCfg (some .drainRev) [] [] r [] []))
        (f.length + 1)
  | [] =>
      evalsToInTime_step
        (by
          change some (TM2.stepAux (naeProg .drainFlip) none (mkNaeStk [] [] r [] [])) = _
          simp only [naeProg, TM2.stepAux, mkNaeStk_flipBuf, update_mkNaeStk_flipBuf,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl)
        (EvalsToInTime.refl _ _)
  | b :: bs => by
      have hstep : naeTM.step (mkNaeCfg (some .drainFlip) [] [] r (b :: bs) []) =
          some (mkNaeCfg (some .drainFlip) [] [] r bs []) := by
        change some (TM2.stepAux (naeProg .drainFlip) none (mkNaeStk [] [] r (b :: bs) [])) = _
        simp only [naeProg, TM2.stepAux, mkNaeStk_flipBuf, update_mkNaeStk_flipBuf,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        rfl
      exact evalsToInTime_step hstep (evals_drainFlip r bs)

private def evals_drainRev :
    ∀ (r : List Bool),
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .drainRev) [] [] r [] [])
        (some (mkNaeCfg (some .loadUnsat) [] [] [] [] []))
        (r.length + 1)
  | [] =>
      evalsToInTime_step
        (by
          change some (TM2.stepAux (naeProg .drainRev) none (mkNaeStk [] [] [] [] [])) = _
          simp only [naeProg, TM2.stepAux, mkNaeStk_revOut, update_mkNaeStk_revOut,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl)
        (EvalsToInTime.refl _ _)
  | b :: bs => by
      have hstep : naeTM.step (mkNaeCfg (some .drainRev) [] [] (b :: bs) [] []) =
          some (mkNaeCfg (some .drainRev) [] [] bs [] []) := by
        change some (TM2.stepAux (naeProg .drainRev) none (mkNaeStk [] [] (b :: bs) [] [])) = _
        simp only [naeProg, TM2.stepAux, mkNaeStk_revOut, update_mkNaeStk_revOut,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        rfl
      exact evalsToInTime_step hstep (evals_drainRev bs)

private def evals_loadUnsat :
    EvalsToInTime naeTM.step
      (mkNaeCfg (some .loadUnsat) [] [] [] [] [])
      (some (mkNaeCfg (some .emitOut) [] [] unsat3Bitstring.reverse [] []))
      1 :=
  evalsToInTime_step
    (by
      change some (TM2.stepAux (naeProg .loadUnsat) none (mkNaeStk [] [] [] [] [])) = _
      simp only [naeProg, pushBits, unsat3Bitstring, TM2.stepAux, mkNaeStk_revOut,
        update_mkNaeStk_revOut]
      rfl)
    (EvalsToInTime.refl _ _)

private def evals_emitOut :
    ∀ (r o : List Bool),
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .emitOut) [] o r [] [])
        (some (mkNaeCfg none [] (bitEncode r.reverse ++ o) [] [] []))
        (r.length + 1)
  | [], o =>
      evalsToInTime_step
        (by
          change some (TM2.stepAux (naeProg .emitOut) none (mkNaeStk [] o [] [] [])) = _
          simp only [naeProg, TM2.stepAux, mkNaeStk_revOut, update_mkNaeStk_revOut,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rfl)
        (EvalsToInTime.refl _ _)
  | b :: bs, o => by
      have hstep : naeTM.step (mkNaeCfg (some .emitOut) [] o (b :: bs) [] []) =
          some (mkNaeCfg (some .emitOut) [] (true :: b :: false :: o) bs [] []) := by
        change some (TM2.stepAux (naeProg .emitOut) none (mkNaeStk [] o (b :: bs) [] [])) = _
        simp only [naeProg, TM2.stepAux, mkNaeStk_revOut, mkNaeStk_out,
          update_mkNaeStk_revOut, update_mkNaeStk_out,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
        rfl
      have hrest := evals_emitOut bs (true :: b :: false :: o)
      have heq : bitEncode bs.reverse ++ (true :: b :: false :: o) =
          bitEncode (b :: bs).reverse ++ o := by
        rw [List.reverse_cons, bitEncode_list_append, List.append_assoc]
        rfl
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private lemma mkNaeCfg_halt (l : List Bool) :
    mkNaeCfg none [] l [] [] [] = haltList naeTM l := by
  unfold mkNaeCfg haltList
  congr 1; funext k; cases k <;> rfl

private lemma mkNaeCfg_init (l : List Bool) :
    mkNaeCfg (some .pol0) l [] [] [] [] = initList naeTM l := by
  unfold mkNaeCfg initList
  congr 1; funext k; cases k <;> rfl

private def evals_fail (r f : List Bool) :
    EvalsToInTime naeTM.step
      (mkNaeCfg (some .drainFlip) [] [] r f [])
      (some (haltList naeTM (bitEncode unsat3Bitstring)))
      (f.length + r.length + 16) := by
  have h1 := evals_drainFlip r f
  have h2 := evals_drainRev r
  have h3 := evals_loadUnsat
  have h4 := evals_emitOut unsat3Bitstring.reverse []
  rw [List.reverse_reverse, List.append_nil, mkNaeCfg_halt] at h4
  have hc := ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans _ _ _ _ _ _ h4
  exact evalsToInTime_mono hc (by simp [unsat3Bitstring]; omega)

private def evals_un {lbl nextLbl : NaeLabel} (hm : naeProg lbl = unStmt lbl nextLbl) :
    ∀ (bits r f : List Bool),
      (∀ u rest, splitUnary bits = some (u, rest) →
        EvalsToInTime naeTM.step
          (mkNaeCfg (some lbl) (bitEncode bits) [] r f [])
          (some (mkNaeCfg (some nextLbl) (bitEncode rest) [] (u.reverse ++ r) (u.reverse ++ f) []))
          u.length) ×
      (splitUnary bits = none →
        EvalsToInTime naeTM.step
          (mkNaeCfg (some lbl) (bitEncode bits) [] r f [])
          (some (mkNaeCfg (some .drainFlip) [] [] (bits.reverse ++ r) (bits.reverse ++ f) []))
          (bits.length + 1))
  | [], r, f =>
      ⟨fun _ _ h => by simp [splitUnary] at h,
       fun _ => evalsToInTime_step (step_un_nil hm [] r f []) (EvalsToInTime.refl _ _)⟩
  | false :: rest, r, f =>
      ⟨fun u rest' h => by
          simp only [splitUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact evalsToInTime_step (step_un_false hm rest [] r f []) (EvalsToInTime.refl _ _),
       fun h => by simp [splitUnary] at h⟩
  | true :: rest, r, f => by
      rcases evals_un hm rest (true :: r) (true :: f) with ⟨ih_some, ih_none⟩
      refine ⟨fun u rest' h => ?_, fun h => ?_⟩
      · cases hu' : splitUnary rest with
        | none => simp [splitUnary, hu'] at h
        | some p =>
            rcases p with ⟨u', rest''⟩
            simp only [splitUnary, hu', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hstep := step_un_true hm rest [] r f []
            have hrest := ih_some u' rest'' hu'
            have heq1 : u'.reverse ++ true :: r = (true :: u').reverse ++ r := by simp
            have heq2 : u'.reverse ++ true :: f = (true :: u').reverse ++ f := by simp
            rw [heq1, heq2] at hrest
            exact evalsToInTime_step hstep hrest
      · simp only [splitUnary, Option.map_eq_none_iff] at h
        have hstep := step_un_true hm rest [] r f []
        have hrest := ih_none h
        have heq1 : rest.reverse ++ true :: r = (true :: rest).reverse ++ r := by simp
        have heq2 : rest.reverse ++ true :: f = (true :: rest).reverse ++ f := by simp
        rw [heq1, heq2] at hrest
        exact evalsToInTime_step hstep hrest

private def evals_lit {polLbl unLbl nextLbl eofLbl : NaeLabel}
    (hp : naeProg polLbl = polStmt eofLbl unLbl)
    (hu : naeProg unLbl = unStmt unLbl nextLbl)
    (bits r f : List Bool) :
    (∀ o fl rest, splitLit bits = some (o, fl, rest) →
      EvalsToInTime naeTM.step
        (mkNaeCfg (some polLbl) (bitEncode bits) [] r f [])
        (some (mkNaeCfg (some nextLbl) (bitEncode rest) [] (o.reverse ++ r) (fl.reverse ++ f) []))
        o.length) ×
    (splitLit bits = none → (bits ≠ [] ∨ eofLbl = .drainFlip) →
      EvalsToInTime naeTM.step
        (mkNaeCfg (some polLbl) (bitEncode bits) [] r f [])
        (some (haltList naeTM (bitEncode unsat3Bitstring)))
        (3 * bits.length + f.length + r.length + 17)) := by
  cases bits with
  | nil =>
      refine ⟨fun _ _ _ h => by simp [splitLit] at h, fun _ hne => ?_⟩
      have heof : eofLbl = .drainFlip := hne.resolve_left (not_not.mpr rfl)
      subst heof
      have h1 := evalsToInTime_step (step_pol_nil hp [] r f []) (evals_fail r f)
      exact evalsToInTime_mono h1 (by omega)
  | cons p t =>
      rcases evals_un hu t (p :: r) ((!p) :: f) with ⟨hun_some, hun_none⟩
      refine ⟨fun o fl rest h => ?_, fun h _ => ?_⟩
      · cases hu' : splitUnary t with
        | none => simp [splitLit, hu'] at h
        | some q =>
            rcases q with ⟨u, rest'⟩
            simp only [splitLit, hu', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hstep := step_pol_cons hp p t [] r f []
            have hrest := hun_some u rest' hu'
            have heq1 : u.reverse ++ p :: r = (p :: u).reverse ++ r := by simp
            have heq2 : u.reverse ++ (!p) :: f = ((!p) :: u).reverse ++ f := by simp
            rw [heq1, heq2] at hrest
            exact evalsToInTime_step hstep hrest
      · simp only [splitLit, Option.map_eq_none_iff] at h
        have hstep := step_pol_cons hp p t [] r f []
        have h1 := evalsToInTime_step hstep (hun_none h)
        have h2 := evals_fail (t.reverse ++ p :: r) (t.reverse ++ (!p) :: f)
        have hc := h1.trans _ _ _ _ _ _ h2
        exact evalsToInTime_mono hc (by simp; omega)

private def evals_clause (b : Bool) (t r : List Bool) :
    (∀ o fl rest, splitClause (b :: t) = some (o, fl, rest) →
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .pol0) (bitEncode (b :: t)) [] r [] [])
        (some (mkNaeCfg (some .pol0) (bitEncode rest) [] ((o ++ fl).reverse ++ r) [] []))
        (3 * o.length + 2)) ×
    (splitClause (b :: t) = none →
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .pol0) (bitEncode (b :: t)) [] r [] [])
        (some (haltList naeTM (bitEncode unsat3Bitstring)))
        (3 * (b :: t).length + r.length + 17)) := by
  have hl1 := evals_lit (polLbl := .pol0) (unLbl := .un0) (nextLbl := .pol1) (eofLbl := .emitOut)
    rfl rfl (b :: t) r []
  constructor
  · intro o fl rest h
    cases h1 : splitLit (b :: t) with
    | none => simp [splitClause, h1] at h
    | some p1 =>
        rcases p1 with ⟨o1, f1, r1⟩
        cases h2 : splitLit r1 with
        | none => simp [splitClause, h1, h2] at h
        | some p2 =>
            rcases p2 with ⟨o2, f2, r2⟩
            cases h3 : splitLit r2 with
            | none => simp [splitClause, h1, h2, h3] at h
            | some p3 =>
                rcases p3 with ⟨o3, f3, r3⟩
                simp only [splitClause, h1, h2, h3, Option.bind_eq_bind, Option.bind_some,
                  Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have he1 := hl1.1 o1 f1 r1 h1
                have he2 := (evals_lit (polLbl := .pol1) (unLbl := .un1) (nextLbl := .pol2)
                  (eofLbl := .drainFlip) rfl rfl r1 (o1.reverse ++ r) (f1.reverse ++ [])).1
                  o2 f2 r2 h2
                have he3 := (evals_lit (polLbl := .pol2) (unLbl := .un2) (nextLbl := .revFlip)
                  (eofLbl := .drainFlip) rfl rfl r2 (o2.reverse ++ (o1.reverse ++ r))
                  (f2.reverse ++ (f1.reverse ++ []))).1 o3 f3 r3 h3
                have hrev := evals_revFlip (bitEncode r3) []
                  (o3.reverse ++ (o2.reverse ++ (o1.reverse ++ r)))
                  (f3.reverse ++ (f2.reverse ++ (f1.reverse ++ []))) []
                have hpush := evals_pushFlip (bitEncode r3) []
                  ((f3.reverse ++ (f2.reverse ++ (f1.reverse ++ []))).reverse ++ [])
                  (o3.reverse ++ (o2.reverse ++ (o1.reverse ++ r)))
                have hc := (((he1.trans _ _ _ _ _ _ he2).trans _ _ _ _ _ _ he3).trans
                  _ _ _ _ _ _ hrev).trans _ _ _ _ _ _ hpush
                have hflen1 := ((splitLit_spec (b :: t)).2 o1 f1 r1 h1).2.1
                have hflen2 := ((splitLit_spec r1).2 o2 f2 r2 h2).2.1
                have hflen3 := ((splitLit_spec r2).2 o3 f3 r3 h3).2.1
                have hstk : ((f3.reverse ++ (f2.reverse ++ (f1.reverse ++ []))).reverse ++ []).reverse ++
                    (o3.reverse ++ (o2.reverse ++ (o1.reverse ++ r))) =
                    (o1 ++ o2 ++ o3 ++ (f1 ++ f2 ++ f3)).reverse ++ r := by
                  simp [List.append_assoc]
                rw [hstk] at hc
                exact evalsToInTime_mono hc (by simp [hflen1, hflen2, hflen3]; omega)
  · intro hnone
    cases h1 : splitLit (b :: t) with
    | none =>
        exact evalsToInTime_mono (hl1.2 h1 (Or.inl (List.cons_ne_nil b t))) (by simp)
    | some p1 =>
        rcases p1 with ⟨o1, f1, r1⟩
        have hsp1 := (splitLit_spec (b :: t)).2 o1 f1 r1 h1
        have he1 := hl1.1 o1 f1 r1 h1
        have hl2 := evals_lit (polLbl := .pol1) (unLbl := .un1) (nextLbl := .pol2)
          (eofLbl := .drainFlip) rfl rfl r1 (o1.reverse ++ r) (f1.reverse ++ [])
        cases h2 : splitLit r1 with
        | none =>
            have he2 := hl2.2 h2 (Or.inr rfl)
            have hc := he1.trans _ _ _ _ _ _ he2
            have hlen1 : o1.length + r1.length = t.length + 1 := by
              have := congrArg List.length hsp1.1; simp at this; omega
            exact evalsToInTime_mono hc (by simp [hsp1.2.1]; omega)
        | some p2 =>
            rcases p2 with ⟨o2, f2, r2⟩
            have hsp2 := (splitLit_spec r1).2 o2 f2 r2 h2
            have he2 := hl2.1 o2 f2 r2 h2
            have hl3 := evals_lit (polLbl := .pol2) (unLbl := .un2) (nextLbl := .revFlip)
              (eofLbl := .drainFlip) rfl rfl r2 (o2.reverse ++ (o1.reverse ++ r))
              (f2.reverse ++ (f1.reverse ++ []))
            cases h3 : splitLit r2 with
            | none =>
                have he3 := hl3.2 h3 (Or.inr rfl)
                have hc := (he1.trans _ _ _ _ _ _ he2).trans _ _ _ _ _ _ he3
                have hlen1 : o1.length + r1.length = t.length + 1 := by
                  have := congrArg List.length hsp1.1; simp at this; omega
                have hlen2 : o2.length + r2.length = r1.length := by
                  have := congrArg List.length hsp2.1; simp at this; omega
                exact evalsToInTime_mono hc (by simp [hsp1.2.1, hsp2.2.1]; omega)
            | some p3 =>
                rcases p3 with ⟨o3, f3, r3⟩
                simp [splitClause, h1, h2, h3] at hnone

private def evals_formula :
    ∀ (fuel : ℕ) (bits r : List Bool), bits.length ≤ fuel →
      EvalsToInTime naeTM.step
        (mkNaeCfg (some .pol0) (bitEncode bits) [] r [] [])
        (some (haltList naeTM (bitEncode
          (match naeReduceAux fuel bits with
           | some y => r.reverse ++ y
           | none => unsat3Bitstring))))
        (6 * bits.length + r.length + 17)
  | 0, bits, r, hfuel => by
      have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
      subst hnil
      simp only [naeReduceAux, List.append_nil, List.length_nil]
      have hstep := step_pol_nil (lbl := .pol0) (eofLbl := .emitOut) (nextLbl := .un0) rfl [] r [] []
      have hemit := evals_emitOut r []
      rw [List.append_nil, mkNaeCfg_halt] at hemit
      exact evalsToInTime_mono (evalsToInTime_step hstep hemit) (by omega)
  | fuel + 1, [], r, _ => by
      simp only [naeReduceAux, List.append_nil, List.length_nil]
      have hstep := step_pol_nil (lbl := .pol0) (eofLbl := .emitOut) (nextLbl := .un0) rfl [] r [] []
      have hemit := evals_emitOut r []
      rw [List.append_nil, mkNaeCfg_halt] at hemit
      exact evalsToInTime_mono (evalsToInTime_step hstep hemit) (by omega)
  | fuel + 1, b :: t, r, hfuel => by
      have hcl := evals_clause b t r
      cases hc : splitClause (b :: t) with
      | none =>
          have hred : naeReduceAux (fuel + 1) (b :: t) = none := by simp [naeReduceAux, hc]
          rw [hred]
          exact evalsToInTime_mono (hcl.2 hc) (by omega)
      | some p =>
          rcases p with ⟨o, fl, rest⟩
          have hsp := (splitClause_spec (b :: t)).2 o fl rest hc
          have hblen : o.length + rest.length = t.length + 1 := by
            have := congrArg List.length hsp.1; simp at this; omega
          have hge : 6 ≤ o.length := hsp.2.2.1
          have hflen : fl.length = o.length := hsp.2.1
          have hrlen : rest.length ≤ fuel := by simp at hfuel; omega
          have he1 := hcl.1 o fl rest hc
          have he2 := evals_formula fuel rest ((o ++ fl).reverse ++ r) hrlen
          have hc_all := he1.trans _ _ _ _ _ _ he2
          have hred : naeReduceAux (fuel + 1) (b :: t) =
              (naeReduceAux fuel rest).map (fun tail => o ++ fl ++ tail) := by
            simp only [naeReduceAux, hc, Option.bind_eq_bind, Option.bind_some]
            cases naeReduceAux fuel rest <;> rfl
          rw [hred]
          cases hrec : naeReduceAux fuel rest with
          | none =>
              rw [hrec] at hc_all
              exact evalsToInTime_mono hc_all (by simp [hflen]; omega)
          | some tail =>
              rw [hrec] at hc_all
              simp only [Option.map_some, List.reverse_append, List.reverse_reverse,
                List.append_assoc] at hc_all ⊢
              exact evalsToInTime_mono hc_all (by simp [hflen]; omega)

private theorem isPolyTime_naeReduce : IsPolyTime naeReduce := by
  refine ⟨{
    tm := naeTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 17
    outputsFun := fun x => by
      have h := evals_formula x.length x [] le_rfl
      have htarget :
          (match naeReduceAux x.length x with
           | some y => [].reverse ++ y
           | none => unsat3Bitstring) = naeReduce x := by
        unfold naeReduce
        cases naeReduceAux x.length x <;> simp
      rw [htarget, mkNaeCfg_init] at h
      have hbound : 6 * x.length + ([] : List Bool).length + 17 ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 17).eval (bitEncode x).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          bitEncode_list_length, List.length_nil]
        omega
      have h' := evalsToInTime_mono h hbound
      have hin : initList naeTM (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
          initList naeTM (bitEncode x) := congrArg (initList naeTM) (List.map_id (bitEncode x))
      have hout : haltList naeTM (List.map (Equiv.refl Bool).invFun (bitEncode (naeReduce x))) =
          haltList naeTM (bitEncode (naeReduce x)) :=
        congrArg (haltList naeTM) (List.map_id (bitEncode (naeReduce x)))
      change EvalsToInTime naeTM.step
        (initList naeTM (List.map (Equiv.refl Bool).invFun (bitEncode x)))
        (some (haltList naeTM (List.map (Equiv.refl Bool).invFun (bitEncode (naeReduce x))))) _
      rw [hin, hout]
      exact h' }⟩

/-! ## Section 5: Main Theorem (`IsPolyTime L_3SAT → IsPolyTime L_NAE3SAT`) -/

theorem main_proof : IsPolyTime L_3SAT → IsPolyTime L_NAE3SAT := by
  intro h3sat
  have hcomp : IsPolyTime (L_3SAT ∘ naeReduce) := isPolyTime_comp_bool isPolyTime_naeReduce h3sat
  have heq : L_3SAT ∘ naeReduce = L_NAE3SAT := by
    funext x
    exact (L_NAE3SAT_eq_L_3SAT_naeReduce x).symm
  rwa [heq] at hcomp


theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H1
  extract_lets Lit' Clause' unary' lit' clause' formula' bnd' R3' L3' RN' LN'
  have hl : ∀ bits, lit' bits = satLit bits := fun bits => by
    cases bits <;> rfl
  have hc : ∀ bits, clause' bits = satClause bits := fun bits => by
    simp only [clause', satClause, Option.bind_eq_bind]
    rw [hl bits]
    cases satLit bits with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      rw [hl a.2]
      cases satLit a.2 with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, hl b.2]
        cases satLit b.2 <;> rfl
  have hf : ∀ k bits, formula' k bits = satFormula k bits := fun k => by
    induction k with
    | zero => intro bits; rfl
    | succ k ih =>
      intro bits
      change (if bits.isEmpty then some [] else
          (clause' bits).bind fun cr => (formula' k cr.2).bind fun cs => some (cr.1 :: cs)) =
        (if bits.isEmpty then some [] else
          (satClause bits).bind fun cr =>
            (satFormula k cr.2).bind fun cs => some (cr.1 :: cs))
      split
      · rfl
      · rw [hc bits]
        cases satClause bits with
        | none => rfl
        | some cr =>
          simp only [Option.bind_some, ih]
          cases satFormula k cr.2 <;> rfl
  have hR3 : R3' = R_3SAT := by
    funext ⟨x, w⟩
    simp only [R3', R_3SAT, bnd', hf]
    cases satFormula x.length x <;> rfl
  have hRN : RN' = R_NAE3SAT := by
    funext ⟨x, w⟩
    simp only [RN', R_NAE3SAT, bnd', hf]
    cases satFormula x.length x <;> rfl
  have hL3 : L3' = L_3SAT := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [L3', L_3SAT, decide_eq_true_eq, hR3]
  have hLN : LN' = L_NAE3SAT := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [LN', L_NAE3SAT, decide_eq_true_eq, hRN]
  rw [hL3, hLN]
  exact main_proof

end Nae3SatTo3Sat

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H1 :=
  Nae3SatTo3Sat.solution
