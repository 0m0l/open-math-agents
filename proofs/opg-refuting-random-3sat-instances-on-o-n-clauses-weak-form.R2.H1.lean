import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2
import Mathlib

/-!
# Polynomial-Time 3SAT Clause-Truncation Preprocessor (`R2.H1`)

Proves `OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H1`:
for any rational `δ` with `0 < δ ≤ d`, given a polynomial-time `FinTM2` decider `f`,
there exists a polynomial-time `FinTM2` decider `g` agreeing with `f` after truncating
every valid `d * n`-clause 3SAT encoding `encInst I` to its first `⌊δ * n⌋.toNat` clauses.

Architecture:
1. Self-contained `FinTM2` composition theorem (`comp_poly_bool`) for composing a
   polynomial-time preprocessor `T : List Bool → List Bool` with a decider `f : List Bool → Bool`.
2. Explicit 8-stack (`Bool`-alphabet), 24-label `FinTM2` preprocessor `truncTM p q hq`
   (where `δ = p / q`) using a fuel-conserving unary counter (`|u| + |fuel| = |x|`) so
   malformed inputs with arbitrarily large encoded `n` still terminate in `O(|x|^2)` steps
   while valid inputs (which always satisfy `n ≤ |encInst I|`) compute `(p * n) / q` exactly.
3. Clean separation of poly-time halting on all inputs from exact semantic correctness on
   valid encodings, bridged by determinism of `TM2.step`.
-/

namespace OPG3SATR2H1

open Computability StateTransition Turing
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-! ## Section 1: `FinTM2` Helpers, Determinism, and Composition -/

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

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

lemma iterate_bind_eq_none_of_step_none {σ : Type*} {f : σ → Option σ} {b : σ}
    (hb : f b = none) : ∀ k : ℕ, (flip bind f)^[k + 1] (some b) = none
  | 0 => hb
  | k + 1 => by
      rw [Function.iterate_succ_apply]
      change (flip bind f)^[k + 1] (f b) = none
      rw [hb]
      exact iterate_bind_none f (k + 1)

lemma evalsToInTime_det {σ : Type*} {f : σ → Option σ} {a b₁ b₂ : σ} {m₁ m₂ : ℕ}
    (h1 : EvalsToInTime f a (some b₁) m₁) (h2 : EvalsToInTime f a (some b₂) m₂)
    (hb1 : f b₁ = none) (hb2 : f b₂ = none) : b₁ = b₂ := by
  rcases Nat.lt_trichotomy h1.steps h2.steps with hlt | heq | hgt
  · have hsplit : h2.steps = (h2.steps - h1.steps - 1 + 1) + h1.steps := by omega
    have h := h2.evals_in_steps
    rw [hsplit, Function.iterate_add_apply, h1.evals_in_steps,
      iterate_bind_eq_none_of_step_none hb1] at h
    cases h
  · have h := h1.evals_in_steps
    rw [heq, h2.evals_in_steps] at h
    exact Option.some.inj h.symm
  · have hsplit : h1.steps = (h1.steps - h2.steps - 1 + 1) + h2.steps := by omega
    have h := h1.evals_in_steps
    rw [hsplit, Function.iterate_add_apply, h2.evals_in_steps,
      iterate_bind_eq_none_of_step_none hb2] at h
    cases h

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

inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

inductive CompLabel (Λ₁ Λ₂ : Type)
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
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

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
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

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
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

theorem comp_poly_bool
    {t : List Bool → List Bool} {f : List Bool → Bool}
    (h1 : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) t)
    (h2 : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) (f ∘ t)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  have : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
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
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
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
          congr 1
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
          congr 1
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
      let n := a.length
      let y := t a
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun a) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun a)).stk
              (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun [f (t a)]) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun [f (t a)])).stk⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun a))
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
          (y.length + 1) := by
        simpa using hrev1 y []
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
      have hp4_raw := h2.outputsFun (t a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun [f (t a)])).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun [f (t a)])).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun [f (t a)])))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end TM2Engine

/-! ## Section 2: Definition of the Clause-Truncation Machine `truncTM` -/

section TruncMachine

inductive TStk
  | inp | out | outRev | buf | fuel | u | u2 | mcopy
  deriving DecidableEq

inductive TLabel
  | countCopy | restoreInp
  | parseNTag | parseNBit | parseNEnd
  | b2uPop | b2uDbl | b2uMove | drainFuel
  | mulP | divQ
  | encMCheck | encMHalve | encMRestore
  | skipMTag | skipMBit | skipMEnd
  | copyLitStart | copyNatTag | copyNatBit | copyNatEnd
  | drainInp | revOut | done
  deriving DecidableEq

abbrev TState (q : ℕ) := Option Bool × Bool × Fin q

def initS {q : ℕ} (hq : 0 < q) : TState q := (none, false, ⟨0, hq⟩)

def mkTStk (inp out outRev buf fuel u u2 mcopy : List Bool) : TStk → List Bool
  | .inp => inp
  | .out => out
  | .outRev => outRev
  | .buf => buf
  | .fuel => fuel
  | .u => u
  | .u2 => u2
  | .mcopy => mcopy

@[simp] lemma mkTStk_inp (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .inp = inp := rfl
@[simp] lemma mkTStk_out (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .out = out := rfl
@[simp] lemma mkTStk_outRev (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .outRev = outRev := rfl
@[simp] lemma mkTStk_buf (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .buf = buf := rfl
@[simp] lemma mkTStk_fuel (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .fuel = fuel := rfl
@[simp] lemma mkTStk_u (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .u = u := rfl
@[simp] lemma mkTStk_u2 (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .u2 = u2 := rfl
@[simp] lemma mkTStk_mcopy (inp out outRev buf fuel u u2 mcopy : List Bool) :
    mkTStk inp out outRev buf fuel u u2 mcopy .mcopy = mcopy := rfl

@[simp] lemma update_mkTStk_inp (inp inp' out outRev buf fuel u u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .inp inp' =
      mkTStk inp' out outRev buf fuel u u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_out (inp out out' outRev buf fuel u u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .out out' =
      mkTStk inp out' outRev buf fuel u u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_outRev (inp out outRev outRev' buf fuel u u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .outRev outRev' =
      mkTStk inp out outRev' buf fuel u u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_buf (inp out outRev buf buf' fuel u u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .buf buf' =
      mkTStk inp out outRev buf' fuel u u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_fuel (inp out outRev buf fuel fuel' u u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .fuel fuel' =
      mkTStk inp out outRev buf fuel' u u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_u (inp out outRev buf fuel u u' u2 mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .u u' =
      mkTStk inp out outRev buf fuel u' u2 mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_u2 (inp out outRev buf fuel u u2 u2' mcopy : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .u2 u2' =
      mkTStk inp out outRev buf fuel u u2' mcopy := by
  funext k; cases k <;> rfl

@[simp] lemma update_mkTStk_mcopy (inp out outRev buf fuel u u2 mcopy mcopy' : List Bool) :
    Function.update (mkTStk inp out outRev buf fuel u u2 mcopy) .mcopy mcopy' =
      mkTStk inp out outRev buf fuel u u2 mcopy' := by
  funext k; cases k <;> rfl

abbrev TStmt (q : ℕ) := TM2.Stmt (fun _ : TStk => Bool) TLabel (TState q)

def pushU2 {q : ℕ} : ℕ → TStmt q → TStmt q
  | 0, next => next
  | n + 1, next => .push .u2 (fun _ => true) (pushU2 n next)

lemma stepAux_pushU2 {q : ℕ} (n : ℕ) (next : TStmt q)
    (v : TState q) (inp out outRev buf fuel u u2 mcopy : List Bool) :
    TM2.stepAux (pushU2 n next) v (mkTStk inp out outRev buf fuel u u2 mcopy) =
      TM2.stepAux next v (mkTStk inp out outRev buf fuel u (List.replicate n true ++ u2) mcopy) := by
  induction n generalizing u2 with
  | zero => rfl
  | succ n ih =>
      simp only [pushU2, TM2.stepAux, mkTStk_u2, update_mkTStk_u2]
      rw [ih (true :: u2)]
      simp [List.replicate_succ']

def truncStmt (p q : ℕ) (hq : 0 < q) : TLabel → TStmt q
  | .countCopy =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .buf (fun s => s.1.getD false)
            (.push .fuel (fun _ => true)
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .countCopy))))
          (.goto fun _ => .restoreInp))
  | .restoreInp =>
      .pop .buf (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .inp (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .restoreInp)))
          (.goto fun _ => .parseNTag))
  | .parseNTag =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.branch (fun s => s.1.getD false)
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .parseNBit))
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .parseNEnd))))
          (.goto fun _ => .b2uPop))
  | .parseNBit =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.push .buf (fun s => s.1.getD false)
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .parseNTag))))
          (.goto fun _ => .b2uPop))
  | .parseNEnd =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .b2uPop)))
          (.goto fun _ => .b2uPop))
  | .b2uPop =>
      .pop .buf (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.1.getD false, s.2.2)) (.goto fun _ => .b2uDbl))
          (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .drainFuel)))
  | .b2uDbl =>
      .pop .u (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .u2 (fun _ => true)
            (.pop .fuel (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .u2 (fun _ => true)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .b2uDbl)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .b2uDbl)))))
          (.branch (fun s => s.2.1)
            (.pop .fuel (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .u2 (fun _ => true)
                  (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .b2uMove)))
                (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .b2uMove))))
            (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .b2uMove))))
  | .b2uMove =>
      .pop .u2 (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .u (fun _ => true)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .b2uMove)))
          (.goto fun _ => .b2uPop))
  | .drainFuel =>
      .pop .fuel (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .drainFuel))
          (.goto fun _ => .mulP))
  | .mulP =>
      .pop .u (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (pushU2 p (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .mulP)))
          (.goto fun _ => .divQ))
  | .divQ =>
      .pop .u2 (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.branch (fun s => decide (s.2.2.val + 1 = q))
            (.push .u (fun _ => true)
              (.push .mcopy (fun _ => true)
                (.push .mcopy (fun _ => true)
                  (.push .mcopy (fun _ => true)
                    (.load (fun _ => (none, false, ⟨0, hq⟩)) (.goto fun _ => .divQ))))))
            (.load (fun s => (none, false,
              if h : s.2.2.val + 1 < q then ⟨s.2.2.val + 1, h⟩ else ⟨0, hq⟩))
              (.goto fun _ => .divQ)))
          (.load (fun _ => (none, false, ⟨0, hq⟩)) (.goto fun _ => .encMCheck)))
  | .encMCheck =>
      .peek .u (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .encMHalve))
          (.push .outRev (fun _ => false)
            (.push .outRev (fun _ => false)
              (.goto fun _ => .skipMTag))))
  | .encMHalve =>
      .pop .u (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.branch (fun s => s.2.1)
            (.push .u2 (fun _ => true)
              (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .encMHalve)))
            (.load (fun s => (none, true, s.2.2)) (.goto fun _ => .encMHalve)))
          (.push .outRev (fun _ => true)
            (.push .outRev (fun s => s.2.1)
              (.load (fun s => (none, false, s.2.2)) (.goto fun _ => .encMRestore)))))
  | .encMRestore =>
      .pop .u2 (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .u (fun _ => true)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .encMRestore)))
          (.goto fun _ => .encMCheck))
  | .skipMTag =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.branch (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .skipMBit))
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .skipMEnd)))
          (.goto fun _ => .copyLitStart))
  | .skipMBit =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .skipMTag))
          (.goto fun _ => .copyLitStart))
  | .skipMEnd =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyLitStart))
          (.goto fun _ => .copyLitStart))
  | .copyLitStart =>
      .pop .mcopy (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.pop .inp (fun s o => (o, s.2.1, s.2.2))
            (.branch (fun s => s.1.isSome)
              (.push .outRev (fun s => s.1.getD false)
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyNatTag)))
              (.goto fun _ => .copyLitStart)))
          (.goto fun _ => .drainInp))
  | .copyNatTag =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.branch (fun s => s.1.getD false)
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyNatBit))
              (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyNatEnd))))
          (.goto fun _ => .copyLitStart))
  | .copyNatBit =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyNatTag)))
          (.goto fun _ => .copyLitStart))
  | .copyNatEnd =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .outRev (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .copyLitStart)))
          (.goto fun _ => .copyLitStart))
  | .drainInp =>
      .pop .inp (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .drainInp))
          (.goto fun _ => .revOut))
  | .revOut =>
      .pop .outRev (fun s o => (o, s.2.1, s.2.2))
        (.branch (fun s => s.1.isSome)
          (.push .out (fun s => s.1.getD false)
            (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .revOut)))
          (.goto fun _ => .done))
  | .done => .halt

def truncTM (p q : ℕ) (hq : 0 < q) : FinTM2 where
  K := TStk
  kFin := Fintype.ofEquiv (Fin 8)
    { toFun := fun i => match i.val with
        | 0 => .inp | 1 => .out | 2 => .outRev | 3 => .buf
        | 4 => .fuel | 5 => .u | 6 => .u2 | _ => .mcopy
      invFun := fun
        | .inp => 0 | .out => 1 | .outRev => 2 | .buf => 3
        | .fuel => 4 | .u => 5 | .u2 => 6 | .mcopy => 7
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := TLabel
  ΛFin := Fintype.ofEquiv (Fin 24)
    { toFun := fun i => match i.val with
        | 0 => .countCopy | 1 => .restoreInp
        | 2 => .parseNTag | 3 => .parseNBit | 4 => .parseNEnd
        | 5 => .b2uPop | 6 => .b2uDbl | 7 => .b2uMove | 8 => .drainFuel
        | 9 => .mulP | 10 => .divQ
        | 11 => .encMCheck | 12 => .encMHalve | 13 => .encMRestore
        | 14 => .skipMTag | 15 => .skipMBit | 16 => .skipMEnd
        | 17 => .copyLitStart | 18 => .copyNatTag | 19 => .copyNatBit | 20 => .copyNatEnd
        | 21 => .drainInp | 22 => .revOut | _ => .done
      invFun := fun
        | .countCopy => 0 | .restoreInp => 1
        | .parseNTag => 2 | .parseNBit => 3 | .parseNEnd => 4
        | .b2uPop => 5 | .b2uDbl => 6 | .b2uMove => 7 | .drainFuel => 8
        | .mulP => 9 | .divQ => 10
        | .encMCheck => 11 | .encMHalve => 12 | .encMRestore => 13
        | .skipMTag => 14 | .skipMBit => 15 | .skipMEnd => 16
        | .copyLitStart => 17 | .copyNatTag => 18 | .copyNatBit => 19 | .copyNatEnd => 20
        | .drainInp => 21 | .revOut => 22 | .done => 23
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }
  main := .countCopy
  σ := TState q
  σFin := inferInstance
  initialState := initS hq
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := truncStmt p q hq

lemma initList_truncTM (p q : ℕ) (hq : 0 < q) (x : List Bool) :
    initList (truncTM p q hq) x =
      ⟨some .countCopy, initS hq, mkTStk x [] [] [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_truncTM (p q : ℕ) (hq : 0 < q) (y : List Bool) :
    haltList (truncTM p q hq) y =
      ⟨none, initS hq, mkTStk [] y [] [] [] [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

lemma truncTM_step (p q : ℕ) (hq : 0 < q) (l : TLabel) (v : TState q) (S : TStk → List Bool) :
    (truncTM p q hq).step ⟨some l, v, S⟩ = some (TM2.stepAux (truncStmt p q hq l) v S) := rfl

/-! ## Section 3: Exact Phase Lemmas (Phases 0, 2, 3, 4, 7) -/

def eval_countCopy (p q : ℕ) (hq : 0 < q) (xs acc : List Bool) (f : ℕ) :
    EvalsToInTime (truncTM p q hq).step
      ⟨some .countCopy, initS hq, mkTStk xs [] [] acc (List.replicate f true) [] [] []⟩
      (some ⟨some .restoreInp, initS hq,
        mkTStk [] [] [] (xs.reverse ++ acc) (List.replicate (xs.length + f) true) [] [] []⟩)
      (xs.length + 1) := by
  induction xs generalizing acc f with
  | nil =>
      have hs : (truncTM p q hq).step
          ⟨some .countCopy, initS hq, mkTStk [] [] [] acc (List.replicate f true) [] [] []⟩ =
          some ⟨some .restoreInp, initS hq, mkTStk [] [] [] acc (List.replicate f true) [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b xs ih =>
      have hs : (truncTM p q hq).step
          ⟨some .countCopy, initS hq, mkTStk (b :: xs) [] [] acc (List.replicate f true) [] [] []⟩ =
          some ⟨some .countCopy, initS hq,
            mkTStk xs [] [] (b :: acc) (List.replicate (f + 1) true) [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
      have hrest := ih (b :: acc) (f + 1)
      have heq1 : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
      have heq2 : xs.length + (f + 1) = (b :: xs).length + f := by simp; omega
      rw [heq1, heq2] at hrest
      exact evalsToInTime_step hs hrest

def eval_restoreInp (p q : ℕ) (hq : 0 < q) (xs acc : List Bool) (f : ℕ) :
    EvalsToInTime (truncTM p q hq).step
      ⟨some .restoreInp, initS hq, mkTStk acc [] [] xs (List.replicate f true) [] [] []⟩
      (some ⟨some .parseNTag, initS hq,
        mkTStk (xs.reverse ++ acc) [] [] [] (List.replicate f true) [] [] []⟩)
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
      have hs : (truncTM p q hq).step
          ⟨some .restoreInp, initS hq, mkTStk acc [] [] [] (List.replicate f true) [] [] []⟩ =
          some ⟨some .parseNTag, initS hq, mkTStk acc [] [] [] (List.replicate f true) [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [List.reverse_nil, List.nil_append, List.length_nil]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b xs ih =>
      have hs : (truncTM p q hq).step
          ⟨some .restoreInp, initS hq, mkTStk acc [] [] (b :: xs) (List.replicate f true) [] [] []⟩ =
          some ⟨some .restoreInp, initS hq,
            mkTStk (b :: acc) [] [] xs (List.replicate f true) [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hrest := ih (b :: acc)
      have heq : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
      rw [heq] at hrest
      exact evalsToInTime_step hs hrest

def eval_b2uDbl (p q : ℕ) (hq : 0 < q) (inp outRev buf : List Bool) (b : Bool) :
    ∀ (u f c : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
          mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true)
            (List.replicate c true) []⟩
        (some ⟨some .b2uMove, initS hq,
          mkTStk inp [] outRev buf
            (List.replicate (f - u - b.toNat) true) []
            (List.replicate (min (c + 2 * u + b.toNat) (c + u + f)) true) []⟩)
        (u + 1) := by
  intro u
  induction u with
  | zero =>
      intro f c
      cases b with
      | false =>
          have hs : (truncTM p q hq).step
              ⟨some .b2uDbl, (none, false, ⟨0, hq⟩),
                mkTStk inp [] outRev buf (List.replicate f true) [] (List.replicate c true) []⟩ =
              some ⟨some .b2uMove, initS hq,
                mkTStk inp [] outRev buf (List.replicate f true) [] (List.replicate c true) []⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          have hm : min (c + 2 * 0 + (false : Bool).toNat) (c + 0 + f) = c := by
            simp only [Bool.toNat_false]; omega
          have hf : f - 0 - (false : Bool).toNat = f := by simp only [Bool.toNat_false]; omega
          rw [hm, hf]
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | true =>
          cases f with
          | zero =>
              have hs : (truncTM p q hq).step
                  ⟨some .b2uDbl, (none, true, ⟨0, hq⟩),
                    mkTStk inp [] outRev buf [] [] (List.replicate c true) []⟩ =
                  some ⟨some .b2uMove, initS hq,
                    mkTStk inp [] outRev buf [] [] (List.replicate c true) []⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              have hm : min (c + 2 * 0 + (true : Bool).toNat) (c + 0 + 0) = c := by
                simp only [Bool.toNat_true]; omega
              have hf : 0 - 0 - (true : Bool).toNat = 0 := rfl
              rw [hm, hf]
              exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
          | succ f =>
              have hs : (truncTM p q hq).step
                  ⟨some .b2uDbl, (none, true, ⟨0, hq⟩),
                    mkTStk inp [] outRev buf (List.replicate (f + 1) true) []
                      (List.replicate c true) []⟩ =
                  some ⟨some .b2uMove, initS hq,
                    mkTStk inp [] outRev buf (List.replicate f true) []
                      (List.replicate (c + 1) true) []⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS,
                  List.replicate_succ]; rfl
              have hm : min (c + 2 * 0 + (true : Bool).toNat) (c + 0 + (f + 1)) = c + 1 := by
                simp only [Bool.toNat_true]; omega
              have hf : f + 1 - 0 - (true : Bool).toNat = f := by
                simp only [Bool.toNat_true]; omega
              rw [hm, hf]
              exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ u ih =>
      intro f c
      cases f with
      | zero =>
          have hs : (truncTM p q hq).step
              ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
                mkTStk inp [] outRev buf [] (List.replicate (u + 1) true)
                  (List.replicate c true) []⟩ =
              some ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
                mkTStk inp [] outRev buf [] (List.replicate u true)
                  (List.replicate (c + 1) true) []⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, List.replicate_succ]; rfl
          have hrest := ih 0 (c + 1)
          have h1 : 0 - u - b.toNat = 0 - (u + 1) - b.toNat := by omega
          have h2 : min (c + 1 + 2 * u + b.toNat) (c + 1 + u + 0) =
              min (c + 2 * (u + 1) + b.toNat) (c + (u + 1) + 0) := by omega
          rw [h1, h2] at hrest
          exact evalsToInTime_step hs hrest
      | succ f =>
          have hs : (truncTM p q hq).step
              ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
                mkTStk inp [] outRev buf (List.replicate (f + 1) true) (List.replicate (u + 1) true)
                  (List.replicate c true) []⟩ =
              some ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
                mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true)
                  (List.replicate (c + 2) true) []⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, List.replicate_succ]; rfl
          have hrest := ih f (c + 2)
          have h1 : f - u - b.toNat = (f + 1) - (u + 1) - b.toNat := by omega
          have h2 : min (c + 2 + 2 * u + b.toNat) (c + 2 + u + f) =
              min (c + 2 * (u + 1) + b.toNat) (c + (u + 1) + (f + 1)) := by omega
          rw [h1, h2] at hrest
          exact evalsToInTime_step hs hrest

def eval_b2uMove (p q : ℕ) (hq : 0 < q) (inp outRev buf : List Bool) (f : ℕ) :
    ∀ (u2 u : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .b2uMove, initS hq,
          mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true)
            (List.replicate u2 true) []⟩
        (some ⟨some .b2uPop, initS hq,
          mkTStk inp [] outRev buf (List.replicate f true) (List.replicate (u2 + u) true) [] []⟩)
        (u2 + 1) := by
  intro u2
  induction u2 with
  | zero =>
      intro u
      have hs : (truncTM p q hq).step
          ⟨some .b2uMove, initS hq,
            mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true) [] []⟩ =
          some ⟨some .b2uPop, initS hq,
            mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true) [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [Nat.zero_add]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ u2 ih =>
      intro u
      have hs : (truncTM p q hq).step
          ⟨some .b2uMove, initS hq,
            mkTStk inp [] outRev buf (List.replicate f true) (List.replicate u true)
              (List.replicate (u2 + 1) true) []⟩ =
          some ⟨some .b2uMove, initS hq,
            mkTStk inp [] outRev buf (List.replicate f true) (List.replicate (u + 1) true)
              (List.replicate u2 true) []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
      have hrest := ih (u + 1)
      have heq : u2 + (u + 1) = (u2 + 1) + u := by omega
      rw [heq] at hrest
      exact evalsToInTime_step hs hrest

def eval_drainFuel (p q : ℕ) (hq : 0 < q) (inp outRev : List Bool) (u : ℕ) :
    ∀ (f : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .drainFuel, initS hq,
          mkTStk inp [] outRev [] (List.replicate f true) (List.replicate u true) [] []⟩
        (some ⟨some .mulP, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate u true) [] []⟩)
        (f + 1) := by
  intro f
  induction f with
  | zero =>
      have hs : (truncTM p q hq).step
          ⟨some .drainFuel, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) [] []⟩ =
          some ⟨some .mulP, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ f ih =>
      have hs : (truncTM p q hq).step
          ⟨some .drainFuel, initS hq,
            mkTStk inp [] outRev [] (List.replicate (f + 1) true) (List.replicate u true) [] []⟩ =
          some ⟨some .drainFuel, initS hq,
            mkTStk inp [] outRev [] (List.replicate f true) (List.replicate u true) [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
      exact evalsToInTime_step hs ih

def capBits (L : ℕ) (acc : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun a b => min (2 * a + b.toNat) L) acc

lemma capBits_le (L acc : ℕ) (bs : List Bool) (hacc : acc ≤ L) : capBits L acc bs ≤ L := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons b bs ih =>
      simp only [capBits, List.foldl_cons]
      exact ih (min (2 * acc + b.toNat) L) (min_le_right _ _)

def eval_b2uLoop (p q : ℕ) (hq : 0 < q) (inp outRev : List Bool) (L : ℕ) :
    ∀ (bs : List Bool) (u f : ℕ), u + f = L →
      EvalsToInTime (truncTM p q hq).step
        ⟨some .b2uPop, initS hq,
          mkTStk inp [] outRev bs (List.replicate f true) (List.replicate u true) [] []⟩
        (some ⟨some .mulP, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate (capBits L u bs) true) [] []⟩)
        (bs.length * (2 * L + 3) + (L + 2)) := by
  intro bs
  induction bs with
  | nil =>
      intro u f huf
      have hs : (truncTM p q hq).step
          ⟨some .b2uPop, initS hq,
            mkTStk inp [] outRev [] (List.replicate f true) (List.replicate u true) [] []⟩ =
          some ⟨some .drainFuel, initS hq,
            mkTStk inp [] outRev [] (List.replicate f true) (List.replicate u true) [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have h1 := evalsToInTime_step hs (eval_drainFuel p q hq inp outRev u f)
      have hcap0 : capBits L u [] = u := rfl
      rw [hcap0]
      exact evalsToInTime_mono h1 (by simp only [List.length_nil]; omega)
  | cons b bs ih =>
      intro u f huf
      have hs : (truncTM p q hq).step
          ⟨some .b2uPop, initS hq,
            mkTStk inp [] outRev (b :: bs) (List.replicate f true) (List.replicate u true) [] []⟩ =
          some ⟨some .b2uDbl, (none, b, ⟨0, hq⟩),
            mkTStk inp [] outRev bs (List.replicate f true) (List.replicate u true) [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      let u' := min (2 * u + b.toNat) L
      let f' := f - u - b.toNat
      have hu' : min (0 + 2 * u + b.toNat) (0 + u + f) = u' := by
        dsimp only [u']; omega
      have huf' : u' + f' = L := by
        dsimp only [u', f']; omega
      have h2 := eval_b2uDbl p q hq inp outRev bs b u f 0
      rw [hu'] at h2
      have h3 := eval_b2uMove p q hq inp outRev bs f' u' 0
      simp only [Nat.add_zero] at h3
      have h4 := ih u' f' huf'
      have h12 := evalsToInTime_step hs h2
      have h123 := evalsToInTime_trans h12 h3
      have h1234 := evalsToInTime_trans h123 h4
      have hcap : capBits L u' bs = capBits L u (b :: bs) := rfl
      rw [hcap] at h1234
      have hbound : ((u + 1 + 1) + (u' + 1)) + (bs.length * (2 * L + 3) + (L + 2)) ≤
          (b :: bs).length * (2 * L + 3) + (L + 2) := by
        have huL : u ≤ L := by omega
        have hu'L : u' ≤ L := min_le_right _ _
        have hmul : (bs.length + 1) * (2 * L + 3) = bs.length * (2 * L + 3) + (2 * L + 3) := by ring
        simp only [List.length_cons, hmul]
        omega
      exact evalsToInTime_mono h1234 hbound

def eval_mulP (p q : ℕ) (hq : 0 < q) (inp outRev : List Bool) :
    ∀ (u c : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .mulP, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate u true) (List.replicate c true) []⟩
        (some ⟨some .divQ, initS hq,
          mkTStk inp [] outRev [] [] [] (List.replicate (u * p + c) true) []⟩)
        (u + 1) := by
  intro u
  induction u with
  | zero =>
      intro c
      have hs : (truncTM p q hq).step
          ⟨some .mulP, initS hq,
            mkTStk inp [] outRev [] [] [] (List.replicate c true) []⟩ =
          some ⟨some .divQ, initS hq,
            mkTStk inp [] outRev [] [] [] (List.replicate c true) []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [Nat.zero_mul, Nat.zero_add]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ u ih =>
      intro c
      have hs : (truncTM p q hq).step
          ⟨some .mulP, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate (u + 1) true) (List.replicate c true) []⟩ =
          some ⟨some .mulP, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) (List.replicate (p + c) true) []⟩ := by
        change some (TM2.stepAux (truncStmt p q hq .mulP) _ _) = _
        simp only [truncStmt, TM2.stepAux, mkTStk_u, List.replicate_succ, List.head?_cons,
          Option.isSome_some, cond_true, List.tail_cons, update_mkTStk_u]
        rw [stepAux_pushU2]
        simp only [TM2.stepAux, List.replicate_add]
        rfl
      have hrest := ih (p + c)
      have heq : u * p + (p + c) = (u + 1) * p + c := by rw [Nat.succ_mul]; omega
      rw [heq] at hrest
      exact evalsToInTime_step hs hrest

def eval_divQ (p q : ℕ) (hq : 0 < q) (inp outRev : List Bool) :
    ∀ (k : ℕ) (r : Fin q) (c : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .divQ, (none, false, r),
          mkTStk inp [] outRev [] [] (List.replicate c true) (List.replicate k true)
            (List.replicate (3 * c) true)⟩
        (some ⟨some .encMCheck, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate (c + (r.val + k) / q) true) []
            (List.replicate (3 * (c + (r.val + k) / q)) true)⟩)
        (k + 1) := by
  intro k
  induction k with
  | zero =>
      intro r c
      have hs : (truncTM p q hq).step
          ⟨some .divQ, (none, false, r),
            mkTStk inp [] outRev [] [] (List.replicate c true) [] (List.replicate (3 * c) true)⟩ =
          some ⟨some .encMCheck, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate c true) [] (List.replicate (3 * c) true)⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hdiv : (r.val + 0) / q = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, Nat.add_zero]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ k ih =>
      intro r c
      by_cases hwrap : r.val + 1 = q
      · have hs : (truncTM p q hq).step
            ⟨some .divQ, (none, false, r),
              mkTStk inp [] outRev [] [] (List.replicate c true) (List.replicate (k + 1) true)
                (List.replicate (3 * c) true)⟩ =
            some ⟨some .divQ, (none, false, ⟨0, hq⟩),
              mkTStk inp [] outRev [] [] (List.replicate (c + 1) true) (List.replicate k true)
                (List.replicate (3 * (c + 1)) true)⟩ := by
          have h3 : 3 * (c + 1) = 3 * c + 1 + 1 + 1 := by omega
          rw [h3]
          rw [truncTM_step]; simp [truncStmt, TM2.stepAux, hwrap, List.replicate_succ]; rfl
        have hrest := ih ⟨0, hq⟩ (c + 1)
        have hdiv : c + 1 + (0 + k) / q = c + (r.val + (k + 1)) / q := by
          have : r.val + (k + 1) = k + q := by omega
          rw [this, Nat.zero_add, Nat.add_div_right _ hq]
          omega
        simp only at hrest
        rw [hdiv] at hrest
        exact evalsToInTime_step hs hrest
      · have hlt : r.val + 1 < q := by omega
        have hs : (truncTM p q hq).step
            ⟨some .divQ, (none, false, r),
              mkTStk inp [] outRev [] [] (List.replicate c true) (List.replicate (k + 1) true)
                (List.replicate (3 * c) true)⟩ =
            some ⟨some .divQ, (none, false, ⟨r.val + 1, hlt⟩),
              mkTStk inp [] outRev [] [] (List.replicate c true) (List.replicate k true)
                (List.replicate (3 * c) true)⟩ := by
          rw [truncTM_step]; simp [truncStmt, TM2.stepAux, hwrap, hlt,
            List.replicate_succ]; rfl
        have hrest := ih ⟨r.val + 1, hlt⟩ c
        have hsum : r.val + 1 + k = r.val + (k + 1) := by omega
        simp only [hsum] at hrest
        exact evalsToInTime_step hs hrest

def eval_encMHalve (p q : ℕ) (hq : 0 < q) (inp outRev mcopy : List Bool) :
    ∀ (j c : ℕ) (par : Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .encMHalve, (none, par, ⟨0, hq⟩),
          mkTStk inp [] outRev [] [] (List.replicate j true) (List.replicate c true) mcopy⟩
        (some ⟨some .encMRestore, initS hq,
          mkTStk inp [] (decide ((j + par.toNat) % 2 = 1) :: true :: outRev) [] [] []
            (List.replicate (c + (j + par.toNat) / 2) true) mcopy⟩)
        (j + 1) := by
  intro j
  induction j with
  | zero =>
      intro c par
      have hs : (truncTM p q hq).step
          ⟨some .encMHalve, (none, par, ⟨0, hq⟩),
            mkTStk inp [] outRev [] [] [] (List.replicate c true) mcopy⟩ =
          some ⟨some .encMRestore, initS hq,
            mkTStk inp [] (par :: true :: outRev) [] [] [] (List.replicate c true) mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have h1 : decide ((0 + par.toNat) % 2 = 1) = par := by cases par <;> rfl
      have h2 : c + (0 + par.toNat) / 2 = c := by cases par <;> simp
      rw [h1, h2]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ j ih =>
      intro c par
      cases par with
      | false =>
          have hs : (truncTM p q hq).step
              ⟨some .encMHalve, (none, false, ⟨0, hq⟩),
                mkTStk inp [] outRev [] [] (List.replicate (j + 1) true)
                  (List.replicate c true) mcopy⟩ =
              some ⟨some .encMHalve, (none, true, ⟨0, hq⟩),
                mkTStk inp [] outRev [] [] (List.replicate j true)
                  (List.replicate c true) mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, List.replicate_succ]; rfl
          have hrest := ih c true
          have h1 : j + (true : Bool).toNat = (j + 1) + (false : Bool).toNat := by simp
          rw [h1] at hrest
          exact evalsToInTime_step hs hrest
      | true =>
          have hs : (truncTM p q hq).step
              ⟨some .encMHalve, (none, true, ⟨0, hq⟩),
                mkTStk inp [] outRev [] [] (List.replicate (j + 1) true)
                  (List.replicate c true) mcopy⟩ =
              some ⟨some .encMHalve, (none, false, ⟨0, hq⟩),
                mkTStk inp [] outRev [] [] (List.replicate j true)
                  (List.replicate (c + 1) true) mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, List.replicate_succ]; rfl
          have hrest := ih (c + 1) false
          have h1 : decide ((j + (false : Bool).toNat) % 2 = 1) =
              decide (((j + 1) + (true : Bool).toNat) % 2 = 1) := by
            simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
            have hmod : (j + 1 + 1) % 2 = j % 2 := by omega
            exact congrArg (fun x => decide (x = 1)) hmod.symm
          have h2 : c + 1 + (j + (false : Bool).toNat) / 2 =
              c + ((j + 1) + (true : Bool).toNat) / 2 := by
            simp only [Bool.toNat_false, Bool.toNat_true]; omega
          rw [h1, h2] at hrest
          exact evalsToInTime_step hs hrest

def eval_encMRestore (p q : ℕ) (hq : 0 < q) (inp outRev mcopy : List Bool) :
    ∀ (u2 u : ℕ),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .encMRestore, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate u true) (List.replicate u2 true) mcopy⟩
        (some ⟨some .encMCheck, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate (u2 + u) true) [] mcopy⟩)
        (u2 + 1) := by
  intro u2
  induction u2 with
  | zero =>
      intro u
      have hs : (truncTM p q hq).step
          ⟨some .encMRestore, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) [] mcopy⟩ =
          some ⟨some .encMCheck, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) [] mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [Nat.zero_add]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | succ u2 ih =>
      intro u
      have hs : (truncTM p q hq).step
          ⟨some .encMRestore, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate u true) (List.replicate (u2 + 1) true) mcopy⟩ =
          some ⟨some .encMRestore, initS hq,
            mkTStk inp [] outRev [] [] (List.replicate (u + 1) true) (List.replicate u2 true) mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
      have hrest := ih (u + 1)
      have heq : u2 + (u + 1) = (u2 + 1) + u := by omega
      rw [heq] at hrest
      exact evalsToInTime_step hs hrest

lemma nat_bits_pos {k : ℕ} (hk : 0 < k) :
    Nat.bits k = decide (k % 2 = 1) :: Nat.bits (k / 2) := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have h2 : k = 2 * (k / 2) := by omega
    have hne : k / 2 ≠ 0 := by omega
    conv_lhs => rw [h2]
    rw [Nat.bit0_bits _ hne]
    simp [h0]
  · have h2 : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [h2]
    rw [Nat.bit1_bits]
    simp [h1]

lemma encNat_pos {k : ℕ} (hk : 0 < k) :
    encNat k = true :: decide (k % 2 = 1) :: encNat (k / 2) := by
  unfold encNat
  rw [nat_bits_pos hk]
  simp

lemma nat_bits_length_le (k : ℕ) : (Nat.bits k).length ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      cases k with
      | zero => simp
      | succ k =>
          have hpos : 0 < k + 1 := Nat.succ_pos k
          rw [nat_bits_pos hpos, List.length_cons]
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self hpos (by omega)
          have hih : (Nat.bits ((k + 1) / 2)).length ≤ (k + 1) / 2 := ih ((k + 1) / 2) hlt
          omega

lemma encNat_length_le (k : ℕ) : (encNat k).length ≤ 2 * k + 2 := by
  unfold encNat
  have h1 : ((Nat.bits k).flatMap (fun b => [true, b])).length = 2 * (Nat.bits k).length := by
    induction (Nat.bits k) with
    | nil => simp
    | cons b bs ih => simp [ih]; omega
  simp only [List.length_append, List.length_cons, List.length_nil, h1]
  have := nat_bits_length_le k
  omega

noncomputable def eval_encM (p q : ℕ) (hq : 0 < q) (inp mcopy : List Bool) :
    ∀ (k : ℕ) (outRev : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .encMCheck, initS hq,
          mkTStk inp [] outRev [] [] (List.replicate k true) [] mcopy⟩
        (some ⟨some .skipMTag, initS hq,
          mkTStk inp [] ((encNat k).reverse ++ outRev) [] [] [] [] mcopy⟩)
        (8 * k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro outRev
      cases k with
      | zero =>
          have hs : (truncTM p q hq).step
              ⟨some .encMCheck, initS hq, mkTStk inp [] outRev [] [] [] [] mcopy⟩ =
              some ⟨some .skipMTag, initS hq,
                mkTStk inp [] (false :: false :: outRev) [] [] [] [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          have henc0 : (encNat 0).reverse ++ outRev = false :: false :: outRev := by
            simp [encNat]
          rw [henc0]
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | succ k =>
          have hs : (truncTM p q hq).step
              ⟨some .encMCheck, initS hq,
                mkTStk inp [] outRev [] [] (List.replicate (k + 1) true) [] mcopy⟩ =
              some ⟨some .encMHalve, (none, false, ⟨0, hq⟩),
                mkTStk inp [] outRev [] [] (List.replicate (k + 1) true) [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
          have h1 := eval_encMHalve p q hq inp outRev mcopy (k + 1) 0 false
          simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_add] at h1
          have h2 := eval_encMRestore p q hq inp
            (decide ((k + 1) % 2 = 1) :: true :: outRev) mcopy ((k + 1) / 2) 0
          simp only [Nat.add_zero] at h2
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
          have h3 := ih ((k + 1) / 2) hlt (decide ((k + 1) % 2 = 1) :: true :: outRev)
          have hchain := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_step hs h1) h2) h3
          have hrev : (encNat ((k + 1) / 2)).reverse ++
              (decide ((k + 1) % 2 = 1) :: true :: outRev) =
              (encNat (k + 1)).reverse ++ outRev := by
            rw [encNat_pos (Nat.succ_pos k)]
            simp [List.append_assoc]
          rw [hrev] at hchain
          exact evalsToInTime_mono hchain (by omega)

def eval_drainInp (p q : ℕ) (hq : 0 < q) (outRev : List Bool) :
    ∀ (inp : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .drainInp, initS hq, mkTStk inp [] outRev [] [] [] [] []⟩
        (some ⟨some .revOut, initS hq, mkTStk [] [] outRev [] [] [] [] []⟩)
        (inp.length + 1) := by
  intro inp
  induction inp with
  | nil =>
      have hs : (truncTM p q hq).step
          ⟨some .drainInp, initS hq, mkTStk [] [] outRev [] [] [] [] []⟩ =
          some ⟨some .revOut, initS hq, mkTStk [] [] outRev [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons b inp ih =>
      have hs : (truncTM p q hq).step
          ⟨some .drainInp, initS hq, mkTStk (b :: inp) [] outRev [] [] [] [] []⟩ =
          some ⟨some .drainInp, initS hq, mkTStk inp [] outRev [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      exact evalsToInTime_step hs ih

def eval_revOut (p q : ℕ) (hq : 0 < q) :
    ∀ (outRev acc : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .revOut, initS hq, mkTStk [] acc outRev [] [] [] [] []⟩
        (some (haltList (truncTM p q hq) (outRev.reverse ++ acc)))
        (outRev.length + 2) := by
  intro outRev
  induction outRev with
  | nil =>
      intro acc
      have hs1 : (truncTM p q hq).step
          ⟨some .revOut, initS hq, mkTStk [] acc [] [] [] [] [] []⟩ =
          some ⟨some .done, initS hq, mkTStk [] acc [] [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hs2 : (truncTM p q hq).step
          ⟨some .done, initS hq, mkTStk [] acc [] [] [] [] [] []⟩ =
          some (haltList (truncTM p q hq) acc) := by
        rw [haltList_truncTM]
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      rw [List.reverse_nil, List.nil_append, List.length_nil]
      exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
  | cons b outRev ih =>
      intro acc
      have hs : (truncTM p q hq).step
          ⟨some .revOut, initS hq, mkTStk [] acc (b :: outRev) [] [] [] [] []⟩ =
          some ⟨some .revOut, initS hq, mkTStk [] (b :: acc) outRev [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hrest := ih (b :: acc)
      have heq : outRev.reverse ++ b :: acc = (b :: outRev).reverse ++ acc := by simp
      rw [heq] at hrest
      exact evalsToInTime_step hs hrest

/-! ## Section 4: General Poly-Time Halting on All Inputs -/

lemma eval_parseN_gen (p q : ℕ) (hq : 0 < q) (fuel : List Bool) :
    ∀ (k : ℕ) (inp outRev buf : List Bool), inp.length ≤ k →
      ∃ inp' outRev' buf' : List Bool,
        inp'.length ≤ inp.length ∧
        outRev'.length ≤ outRev.length + inp.length ∧
        buf'.length ≤ buf.length + inp.length ∧
        Nonempty (EvalsToInTime (truncTM p q hq).step
          ⟨some .parseNTag, initS hq, mkTStk inp [] outRev buf fuel [] [] []⟩
          (some ⟨some .b2uPop, initS hq, mkTStk inp' [] outRev' buf' fuel [] [] []⟩)
          (inp.length + 1)) := by
  intro k
  induction k with
  | zero =>
      intro inp outRev buf hlen
      cases inp with
      | nil =>
          refine ⟨[], outRev, buf, by simp, by simp, by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .parseNTag, initS hq, mkTStk [] [] outRev buf fuel [] [] []⟩ =
              some ⟨some .b2uPop, initS hq, mkTStk [] [] outRev buf fuel [] [] []⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro inp outRev buf hlen
      cases inp with
      | nil =>
          refine ⟨[], outRev, buf, by simp, by simp, by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .parseNTag, initS hq, mkTStk [] [] outRev buf fuel [] [] []⟩ =
              some ⟨some .b2uPop, initS hq, mkTStk [] [] outRev buf fuel [] [] []⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons b inp =>
          cases b with
          | false =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .parseNTag, initS hq,
                    mkTStk (false :: inp) [] outRev buf fuel [] [] []⟩ =
                  some ⟨some .parseNEnd, initS hq,
                    mkTStk inp [] (false :: outRev) buf fuel [] [] []⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .parseNEnd, initS hq,
                        mkTStk [] [] (false :: outRev) buf fuel [] [] []⟩ =
                      some ⟨some .b2uPop, initS hq,
                        mkTStk [] [] (false :: outRev) buf fuel [] [] []⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], false :: outRev, buf, by simp, by simp, by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .parseNEnd, initS hq,
                        mkTStk (b2 :: inp) [] (false :: outRev) buf fuel [] [] []⟩ =
                      some ⟨some .b2uPop, initS hq,
                        mkTStk inp [] (b2 :: false :: outRev) buf fuel [] [] []⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨inp, b2 :: false :: outRev, buf,
                    by simp only [List.length_cons]; omega,
                    by simp only [List.length_cons]; omega,
                    by simp only [List.length_cons]; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _)))
                    (by simp only [List.length_cons]; omega)
          | true =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .parseNTag, initS hq,
                    mkTStk (true :: inp) [] outRev buf fuel [] [] []⟩ =
                  some ⟨some .parseNBit, initS hq,
                    mkTStk inp [] (true :: outRev) buf fuel [] [] []⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .parseNBit, initS hq,
                        mkTStk [] [] (true :: outRev) buf fuel [] [] []⟩ =
                      some ⟨some .b2uPop, initS hq,
                        mkTStk [] [] (true :: outRev) buf fuel [] [] []⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], true :: outRev, buf, by simp, by simp, by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .parseNBit, initS hq,
                        mkTStk (b2 :: inp) [] (true :: outRev) buf fuel [] [] []⟩ =
                      some ⟨some .parseNTag, initS hq,
                        mkTStk inp [] (b2 :: true :: outRev) (b2 :: buf) fuel [] [] []⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  obtain ⟨inp', outRev', buf', h1, h2, h3, ⟨heval⟩⟩ :=
                    ih inp (b2 :: true :: outRev) (b2 :: buf)
                      (by simp only [List.length_cons] at hlen; omega)
                  refine ⟨inp', outRev', buf',
                    by simp only [List.length_cons]; omega,
                    by simp only [List.length_cons] at h2 ⊢; omega,
                    by simp only [List.length_cons] at h3 ⊢; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 heval))
                    (by simp only [List.length_cons]; omega)

lemma eval_skipM_gen (p q : ℕ) (hq : 0 < q) (outRev mcopy : List Bool) :
    ∀ (k : ℕ) (inp : List Bool), inp.length ≤ k →
      ∃ inp' : List Bool,
        inp'.length ≤ inp.length ∧
        Nonempty (EvalsToInTime (truncTM p q hq).step
          ⟨some .skipMTag, initS hq, mkTStk inp [] outRev [] [] [] [] mcopy⟩
          (some ⟨some .copyLitStart, initS hq, mkTStk inp' [] outRev [] [] [] [] mcopy⟩)
          (inp.length + 1)) := by
  intro k
  induction k with
  | zero =>
      intro inp hlen
      cases inp with
      | nil =>
          refine ⟨[], by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .skipMTag, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
              some ⟨some .copyLitStart, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro inp hlen
      cases inp with
      | nil =>
          refine ⟨[], by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .skipMTag, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
              some ⟨some .copyLitStart, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons b inp =>
          cases b with
          | false =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .skipMTag, initS hq, mkTStk (false :: inp) [] outRev [] [] [] [] mcopy⟩ =
                  some ⟨some .skipMEnd, initS hq, mkTStk inp [] outRev [] [] [] [] mcopy⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .skipMEnd, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .skipMEnd, initS hq,
                        mkTStk (b2 :: inp) [] outRev [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk inp [] outRev [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨inp, by simp only [List.length_cons]; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _)))
                    (by simp only [List.length_cons]; omega)
          | true =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .skipMTag, initS hq, mkTStk (true :: inp) [] outRev [] [] [] [] mcopy⟩ =
                  some ⟨some .skipMBit, initS hq, mkTStk inp [] outRev [] [] [] [] mcopy⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .skipMBit, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .skipMBit, initS hq,
                        mkTStk (b2 :: inp) [] outRev [] [] [] [] mcopy⟩ =
                      some ⟨some .skipMTag, initS hq,
                        mkTStk inp [] outRev [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  obtain ⟨inp', h1, ⟨heval⟩⟩ :=
                    ih inp (by simp only [List.length_cons] at hlen; omega)
                  refine ⟨inp', by simp only [List.length_cons]; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 heval))
                    (by simp only [List.length_cons]; omega)

lemma eval_copyNat_gen (p q : ℕ) (hq : 0 < q) (mcopy : List Bool) :
    ∀ (k : ℕ) (inp outRev : List Bool), inp.length ≤ k →
      ∃ inp' outRev' : List Bool,
        inp'.length ≤ inp.length ∧
        outRev'.length + inp'.length = outRev.length + inp.length ∧
        Nonempty (EvalsToInTime (truncTM p q hq).step
          ⟨some .copyNatTag, initS hq, mkTStk inp [] outRev [] [] [] [] mcopy⟩
          (some ⟨some .copyLitStart, initS hq, mkTStk inp' [] outRev' [] [] [] [] mcopy⟩)
          (inp.length - inp'.length + 1)) := by
  intro k
  induction k with
  | zero =>
      intro inp outRev hlen
      cases inp with
      | nil =>
          refine ⟨[], outRev, by simp, by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .copyNatTag, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
              some ⟨some .copyLitStart, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro inp outRev hlen
      cases inp with
      | nil =>
          refine ⟨[], outRev, by simp, by simp, ⟨?_⟩⟩
          have hs : (truncTM p q hq).step
              ⟨some .copyNatTag, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ =
              some ⟨some .copyLitStart, initS hq, mkTStk [] [] outRev [] [] [] [] mcopy⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons b inp =>
          cases b with
          | false =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .copyNatTag, initS hq,
                    mkTStk (false :: inp) [] outRev [] [] [] [] mcopy⟩ =
                  some ⟨some .copyNatEnd, initS hq,
                    mkTStk inp [] (false :: outRev) [] [] [] [] mcopy⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .copyNatEnd, initS hq,
                        mkTStk [] [] (false :: outRev) [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk [] [] (false :: outRev) [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], false :: outRev, by simp, by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .copyNatEnd, initS hq,
                        mkTStk (b2 :: inp) [] (false :: outRev) [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk inp [] (b2 :: false :: outRev) [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨inp, b2 :: false :: outRev,
                    by simp only [List.length_cons]; omega,
                    by simp only [List.length_cons]; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _)))
                    (by simp only [List.length_cons]; omega)
          | true =>
              have hs1 : (truncTM p q hq).step
                  ⟨some .copyNatTag, initS hq,
                    mkTStk (true :: inp) [] outRev [] [] [] [] mcopy⟩ =
                  some ⟨some .copyNatBit, initS hq,
                    mkTStk inp [] (true :: outRev) [] [] [] [] mcopy⟩ := by
                rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
              cases inp with
              | nil =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .copyNatBit, initS hq,
                        mkTStk [] [] (true :: outRev) [] [] [] [] mcopy⟩ =
                      some ⟨some .copyLitStart, initS hq,
                        mkTStk [] [] (true :: outRev) [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  refine ⟨[], true :: outRev, by simp, by simp, ⟨?_⟩⟩
                  exact evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
              | cons b2 inp =>
                  have hs2 : (truncTM p q hq).step
                      ⟨some .copyNatBit, initS hq,
                        mkTStk (b2 :: inp) [] (true :: outRev) [] [] [] [] mcopy⟩ =
                      some ⟨some .copyNatTag, initS hq,
                        mkTStk inp [] (b2 :: true :: outRev) [] [] [] [] mcopy⟩ := by
                    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
                  obtain ⟨inp', outRev', h1, h2, ⟨heval⟩⟩ :=
                    ih inp (b2 :: true :: outRev)
                      (by simp only [List.length_cons] at hlen; omega)
                  refine ⟨inp', outRev',
                    by simp only [List.length_cons]; omega,
                    by simp only [List.length_cons] at h2 ⊢; omega, ⟨?_⟩⟩
                  exact evalsToInTime_mono
                    (evalsToInTime_step hs1 (evalsToInTime_step hs2 heval))
                    (by simp only [List.length_cons]; omega)

lemma eval_copyLits_gen (p q : ℕ) (hq : 0 < q) :
    ∀ (m : ℕ) (inp outRev : List Bool),
      ∃ inp' outRev' : List Bool,
        inp'.length ≤ inp.length ∧
        outRev'.length + inp'.length = outRev.length + inp.length ∧
        Nonempty (EvalsToInTime (truncTM p q hq).step
          ⟨some .copyLitStart, initS hq,
            mkTStk inp [] outRev [] [] [] [] (List.replicate m true)⟩
          (some ⟨some .drainInp, initS hq, mkTStk inp' [] outRev' [] [] [] [] []⟩)
          (2 * m + inp.length + 1)) := by
  intro m
  induction m with
  | zero =>
      intro inp outRev
      refine ⟨inp, outRev, le_rfl, rfl, ⟨?_⟩⟩
      have hs : (truncTM p q hq).step
          ⟨some .copyLitStart, initS hq, mkTStk inp [] outRev [] [] [] [] []⟩ =
          some ⟨some .drainInp, initS hq, mkTStk inp [] outRev [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by omega)
  | succ m ih =>
      intro inp outRev
      cases inp with
      | nil =>
          have hs : (truncTM p q hq).step
              ⟨some .copyLitStart, initS hq,
                mkTStk [] [] outRev [] [] [] [] (List.replicate (m + 1) true)⟩ =
              some ⟨some .copyLitStart, initS hq,
                mkTStk [] [] outRev [] [] [] [] (List.replicate m true)⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
          obtain ⟨inp', outRev', h1, h2, ⟨heval⟩⟩ := ih [] outRev
          refine ⟨inp', outRev', h1, h2, ⟨?_⟩⟩
          exact evalsToInTime_mono (evalsToInTime_step hs heval)
            (by simp only [List.length_nil]; omega)
      | cons b inp =>
          have hs : (truncTM p q hq).step
              ⟨some .copyLitStart, initS hq,
                mkTStk (b :: inp) [] outRev [] [] [] [] (List.replicate (m + 1) true)⟩ =
              some ⟨some .copyNatTag, initS hq,
                mkTStk inp [] (b :: outRev) [] [] [] [] (List.replicate m true)⟩ := by
            rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
          obtain ⟨inp1, outRev1, h1, h2, ⟨he1⟩⟩ :=
            eval_copyNat_gen p q hq (List.replicate m true) inp.length inp (b :: outRev) le_rfl
          obtain ⟨inp2, outRev2, h3, h4, ⟨he2⟩⟩ := ih inp1 outRev1
          refine ⟨inp2, outRev2,
            by simp only [List.length_cons]; omega,
            by simp only [List.length_cons] at h2 h4 ⊢; omega, ⟨?_⟩⟩
          have hchain := evalsToInTime_trans (evalsToInTime_step hs he1) he2
          exact evalsToInTime_mono hchain (by simp only [List.length_cons]; omega)

noncomputable def truncPoly (p : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (20 * p + 20) * Polynomial.X + Polynomial.C 30

theorem truncTM_halts_in_poly_time (p q : ℕ) (hq : 0 < q) (x : List Bool) :
    ∃ out : List Bool,
      Nonempty (EvalsToInTime (truncTM p q hq).step
        (initList (truncTM p q hq) x)
        (some (haltList (truncTM p q hq) out))
        ((truncPoly p).eval x.length)) := by
  let L := x.length
  have hp0a := eval_countCopy p q hq x [] 0
  simp only [List.append_nil, Nat.add_zero] at hp0a
  have hp0b := eval_restoreInp p q hq x.reverse [] L
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp0b
  obtain ⟨inp1, outRev1, buf1, hinp1, houtRev1, hbuf1, ⟨hp1⟩⟩ :=
    eval_parseN_gen p q hq (List.replicate L true) L x [] [] le_rfl
  simp only [List.length_nil, Nat.zero_add] at houtRev1 hbuf1
  have hp2 := eval_b2uLoop p q hq inp1 outRev1 L buf1 0 L (Nat.zero_add L)
  let uVal := capBits L 0 buf1
  have huVal : uVal ≤ L := capBits_le L 0 buf1 (Nat.zero_le L)
  have hp3a := eval_mulP p q hq inp1 outRev1 uVal 0
  simp only [Nat.add_zero] at hp3a
  have hp3b := eval_divQ p q hq inp1 outRev1 (uVal * p) ⟨0, hq⟩ 0
  simp only [Nat.zero_add, Nat.mul_zero] at hp3b
  let m' := (uVal * p) / q
  have hm' : m' ≤ p * L := by
    have hmul : uVal * p ≤ L * p := Nat.mul_le_mul_right p huVal
    have hdiv : (uVal * p) / q ≤ uVal * p := Nat.div_le_self _ _
    have hcomm : L * p = p * L := Nat.mul_comm L p
    omega
  have hp4 := eval_encM p q hq inp1 (List.replicate (3 * m') true) m' outRev1
  obtain ⟨inp2, hinp2, ⟨hp5⟩⟩ :=
    eval_skipM_gen p q hq ((encNat m').reverse ++ outRev1) (List.replicate (3 * m') true)
      L inp1 hinp1
  obtain ⟨inp3, outRev3, hinp3, houtRev3, ⟨hp6⟩⟩ :=
    eval_copyLits_gen p q hq (3 * m') inp2 ((encNat m').reverse ++ outRev1)
  have hp7a := eval_drainInp p q hq outRev3 inp3
  have hp7b := eval_revOut p q hq outRev3 []
  simp only [List.append_nil] at hp7b
  refine ⟨outRev3.reverse, ⟨?_⟩⟩
  rw [initList_truncTM]
  have hc1 := evalsToInTime_trans hp0a hp0b
  have hc2 := evalsToInTime_trans hc1 hp1
  have hc3 := evalsToInTime_trans hc2 hp2
  have hc4 := evalsToInTime_trans hc3 hp3a
  have hc5 := evalsToInTime_trans hc4 hp3b
  have hc6 := evalsToInTime_trans hc5 hp4
  have hc7 := evalsToInTime_trans hc6 hp5
  have hc8 := evalsToInTime_trans hc7 hp6
  have hc9 := evalsToInTime_trans hc8 hp7a
  have hc10 := evalsToInTime_trans hc9 hp7b
  have henc_len : (encNat m').length ≤ 2 * m' + 2 := encNat_length_le m'
  have hout3_len : outRev3.length ≤ 2 * (p * L) + 2 * L + 2 := by
    simp only [List.length_append, List.length_reverse] at houtRev3
    omega
  have hbuf_mul : buf1.length * (2 * L + 3) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul_right (2 * L + 3) hbuf1
  have hup : uVal * p ≤ p * L := by
    have := Nat.mul_le_mul_right p huVal
    linarith [Nat.mul_comm L p]
  have hpoly : (truncPoly p).eval L = 2 * L * L + (20 * p + 20) * L + 30 := by
    simp only [truncPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hbound :
      ((((((((((L + 1) + (L + 1)) + (L + 1)) + (buf1.length * (2 * L + 3) + (L + 2))) +
        (uVal + 1)) + (uVal * p + 1)) + (8 * m' + 1)) + (inp1.length + 1)) +
        (2 * (3 * m') + inp2.length + 1)) + (inp3.length + 1)) + (outRev3.length + 2) ≤
      (truncPoly p).eval L := by
    rw [hpoly]
    have hL2 : L * (2 * L + 3) = 2 * L * L + 3 * L := by ring
    have hpL : (20 * p + 20) * L = 20 * (p * L) + 20 * L := by ring
    omega
  exact evalsToInTime_mono hc10 hbound

noncomputable def truncFun (p q : ℕ) (hq : 0 < q) (x : List Bool) : List Bool :=
  Classical.choose (truncTM_halts_in_poly_time p q hq x)

noncomputable def truncComputable (p q : ℕ) (hq : 0 < q) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (truncFun p q hq) where
  tm := truncTM p q hq
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := truncPoly p
  outputsFun := fun x => by
    have h := Classical.choice (Classical.choose_spec (truncTM_halts_in_poly_time p q hq x))
    have h1 : initList (truncTM p q hq) (List.map (Equiv.refl Bool).invFun x) =
        initList (truncTM p q hq) x := congrArg (initList (truncTM p q hq)) (List.map_id x)
    have h2 : haltList (truncTM p q hq) (List.map (Equiv.refl Bool).invFun (truncFun p q hq x)) =
        haltList (truncTM p q hq) (truncFun p q hq x) :=
      congrArg (haltList (truncTM p q hq)) (List.map_id (truncFun p q hq x))
    unfold TM2OutputsInTime
    dsimp only [id_eq, Option.map_some]
    rw [h1, h2]
    exact h

/-! ## Section 5: Exact Semantics on Valid 3SAT Encodings -/

lemma foldl_bits_ge (bs : List Bool) (acc : ℕ) :
    acc ≤ bs.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have h1 : acc ≤ 2 * acc + b.toNat := by omega
      exact le_trans h1 (ih (2 * acc + b.toNat))

lemma capBits_eq_foldl (L : ℕ) (bs : List Bool) (acc : ℕ)
    (h : bs.foldl (fun a b => 2 * a + b.toNat) acc ≤ L) :
    capBits L acc bs = bs.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
      simp only [capBits, List.foldl_cons] at h ⊢
      have hstep : 2 * acc + b.toNat ≤ L :=
        le_trans (foldl_bits_ge bs (2 * acc + b.toNat)) h
      rw [min_eq_left hstep]
      exact ih (2 * acc + b.toNat) h

lemma foldl_rev_bits (n : ℕ) :
    (Nat.bits n).reverse.foldl (fun a b => 2 * a + b.toNat) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hpos : 0 < n + 1 := Nat.succ_pos n
          rw [nat_bits_pos hpos, List.reverse_cons, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self hpos (by omega)
          have hih := ih ((n + 1) / 2) hlt
          rw [hih]
          rcases Nat.mod_two_eq_zero_or_one (n + 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

def eval_parseN_bits (p q : ℕ) (hq : 0 < q) (fuel : List Bool) :
    ∀ (bs rest outRev buf : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .parseNTag, initS hq,
          mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] outRev buf fuel [] [] []⟩
        (some ⟨some .parseNTag, initS hq,
          mkTStk rest [] ((bs.flatMap (fun b => [true, b])).reverse ++ outRev)
            (bs.reverse ++ buf) fuel [] [] []⟩)
        (2 * bs.length) := by
  intro bs
  induction bs with
  | nil =>
      intro rest outRev buf
      rw [List.flatMap_nil, List.reverse_nil, List.nil_append, List.nil_append, List.nil_append,
        List.length_nil, Nat.mul_zero]
      exact EvalsToInTime.refl _ _
  | cons b bs ih =>
      intro rest outRev buf
      have hs1 : (truncTM p q hq).step
          ⟨some .parseNTag, initS hq,
            mkTStk (true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] outRev buf
              fuel [] [] []⟩ =
          some ⟨some .parseNBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] (true :: outRev) buf
              fuel [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hs2 : (truncTM p q hq).step
          ⟨some .parseNBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] (true :: outRev) buf
              fuel [] [] []⟩ =
          some ⟨some .parseNTag, initS hq,
            mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] (b :: true :: outRev)
              (b :: buf) fuel [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hrest := ih rest (b :: true :: outRev) (b :: buf)
      have heq1 : (bs.flatMap (fun b => [true, b])).reverse ++ b :: true :: outRev =
          ((b :: bs).flatMap (fun b => [true, b])).reverse ++ outRev := by
        simp [List.append_assoc]
      have heq2 : bs.reverse ++ b :: buf = (b :: bs).reverse ++ buf := by simp
      rw [heq1, heq2] at hrest
      have hstep := evalsToInTime_step hs1 (evalsToInTime_step hs2 hrest)
      have hcat : (b :: bs).flatMap (fun b => [true, b]) ++ rest =
          true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest) := by
        simp [List.flatMap_cons]
      rw [hcat]
      exact evalsToInTime_mono hstep (by simp only [List.length_cons]; omega)

lemma eval_parseN_exact (p q : ℕ) (hq : 0 < q) (fuel : List Bool) (n : ℕ) (rest : List Bool) :
    ∃ t : ℕ, Nonempty (EvalsToInTime (truncTM p q hq).step
      ⟨some .parseNTag, initS hq, mkTStk (encNat n ++ rest) [] [] [] fuel [] [] []⟩
      (some ⟨some .b2uPop, initS hq,
        mkTStk rest [] (encNat n).reverse (Nat.bits n).reverse fuel [] [] []⟩)
      t) := by
  have h1 := eval_parseN_bits p q hq fuel (Nat.bits n) (false :: false :: rest) [] []
  simp only [List.append_nil] at h1
  have hs1 : (truncTM p q hq).step
      ⟨some .parseNTag, initS hq,
        mkTStk (false :: false :: rest) [] ((Nat.bits n).flatMap (fun b => [true, b])).reverse
          (Nat.bits n).reverse fuel [] [] []⟩ =
      some ⟨some .parseNEnd, initS hq,
        mkTStk (false :: rest) [] (false :: ((Nat.bits n).flatMap (fun b => [true, b])).reverse)
          (Nat.bits n).reverse fuel [] [] []⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have hs2 : (truncTM p q hq).step
      ⟨some .parseNEnd, initS hq,
        mkTStk (false :: rest) [] (false :: ((Nat.bits n).flatMap (fun b => [true, b])).reverse)
          (Nat.bits n).reverse fuel [] [] []⟩ =
      some ⟨some .b2uPop, initS hq,
        mkTStk rest [] (false :: false :: ((Nat.bits n).flatMap (fun b => [true, b])).reverse)
          (Nat.bits n).reverse fuel [] [] []⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have h2 := evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
  refine ⟨2 * (Nat.bits n).length + 2, ⟨?_⟩⟩
  have hcat : encNat n ++ rest = (Nat.bits n).flatMap (fun b => [true, b]) ++ (false :: false :: rest) := by
    simp [encNat, List.append_assoc]
  have hrev : false :: false :: ((Nat.bits n).flatMap (fun b => [true, b])).reverse =
      (encNat n).reverse := by
    simp [encNat]
  rw [hcat, ← hrev]
  exact evalsToInTime_trans h1 h2

def eval_skipM_bits (p q : ℕ) (hq : 0 < q) (outRev mcopy : List Bool) :
    ∀ (bs rest : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .skipMTag, initS hq,
          mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] outRev [] [] [] [] mcopy⟩
        (some ⟨some .skipMTag, initS hq, mkTStk rest [] outRev [] [] [] [] mcopy⟩)
        (2 * bs.length) := by
  intro bs
  induction bs with
  | nil =>
      intro rest
      rw [List.flatMap_nil, List.nil_append, List.length_nil, Nat.mul_zero]
      exact EvalsToInTime.refl _ _
  | cons b bs ih =>
      intro rest
      have hs1 : (truncTM p q hq).step
          ⟨some .skipMTag, initS hq,
            mkTStk (true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] outRev [] [] [] []
              mcopy⟩ =
          some ⟨some .skipMBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] outRev [] [] [] []
              mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hs2 : (truncTM p q hq).step
          ⟨some .skipMBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] outRev [] [] [] []
              mcopy⟩ =
          some ⟨some .skipMTag, initS hq,
            mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] outRev [] [] [] [] mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hstep := evalsToInTime_step hs1 (evalsToInTime_step hs2 (ih rest))
      have hcat : (b :: bs).flatMap (fun b => [true, b]) ++ rest =
          true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest) := by
        simp [List.flatMap_cons]
      rw [hcat]
      exact evalsToInTime_mono hstep (by simp only [List.length_cons]; omega)

lemma eval_skipM_exact (p q : ℕ) (hq : 0 < q) (outRev mcopy : List Bool)
    (m : ℕ) (rest : List Bool) :
    ∃ t : ℕ, Nonempty (EvalsToInTime (truncTM p q hq).step
      ⟨some .skipMTag, initS hq, mkTStk (encNat m ++ rest) [] outRev [] [] [] [] mcopy⟩
      (some ⟨some .copyLitStart, initS hq, mkTStk rest [] outRev [] [] [] [] mcopy⟩)
      t) := by
  have h1 := eval_skipM_bits p q hq outRev mcopy (Nat.bits m) (false :: false :: rest)
  have hs1 : (truncTM p q hq).step
      ⟨some .skipMTag, initS hq,
        mkTStk (false :: false :: rest) [] outRev [] [] [] [] mcopy⟩ =
      some ⟨some .skipMEnd, initS hq,
        mkTStk (false :: rest) [] outRev [] [] [] [] mcopy⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have hs2 : (truncTM p q hq).step
      ⟨some .skipMEnd, initS hq,
        mkTStk (false :: rest) [] outRev [] [] [] [] mcopy⟩ =
      some ⟨some .copyLitStart, initS hq,
        mkTStk rest [] outRev [] [] [] [] mcopy⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have h2 := evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
  refine ⟨2 * (Nat.bits m).length + 2, ⟨?_⟩⟩
  have hcat : encNat m ++ rest = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: false :: rest) := by
    simp [encNat, List.append_assoc]
  rw [hcat]
  exact evalsToInTime_trans h1 h2

def eval_copyNat_bits (p q : ℕ) (hq : 0 < q) (mcopy : List Bool) :
    ∀ (bs rest outRev : List Bool),
      EvalsToInTime (truncTM p q hq).step
        ⟨some .copyNatTag, initS hq,
          mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] outRev [] [] [] [] mcopy⟩
        (some ⟨some .copyNatTag, initS hq,
          mkTStk rest [] ((bs.flatMap (fun b => [true, b])).reverse ++ outRev) [] [] [] [] mcopy⟩)
        (2 * bs.length) := by
  intro bs
  induction bs with
  | nil =>
      intro rest outRev
      rw [List.flatMap_nil, List.nil_append, List.reverse_nil, List.nil_append, List.length_nil,
        Nat.mul_zero]
      exact EvalsToInTime.refl _ _
  | cons b bs ih =>
      intro rest outRev
      have hs1 : (truncTM p q hq).step
          ⟨some .copyNatTag, initS hq,
            mkTStk (true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] outRev [] [] [] []
              mcopy⟩ =
          some ⟨some .copyNatBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] (true :: outRev) [] [] [] []
              mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hs2 : (truncTM p q hq).step
          ⟨some .copyNatBit, initS hq,
            mkTStk (b :: (bs.flatMap (fun b => [true, b]) ++ rest)) [] (true :: outRev) [] [] [] []
              mcopy⟩ =
          some ⟨some .copyNatTag, initS hq,
            mkTStk (bs.flatMap (fun b => [true, b]) ++ rest) [] (b :: true :: outRev) [] [] [] []
              mcopy⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      have hrest := ih rest (b :: true :: outRev)
      have heq : (bs.flatMap (fun b => [true, b])).reverse ++ b :: true :: outRev =
          ((b :: bs).flatMap (fun b => [true, b])).reverse ++ outRev := by
        simp [List.append_assoc]
      rw [heq] at hrest
      have hstep := evalsToInTime_step hs1 (evalsToInTime_step hs2 hrest)
      have hcat : (b :: bs).flatMap (fun b => [true, b]) ++ rest =
          true :: b :: (bs.flatMap (fun b => [true, b]) ++ rest) := by
        simp [List.flatMap_cons]
      rw [hcat]
      exact evalsToInTime_mono hstep (by simp only [List.length_cons]; omega)

lemma eval_copyNat_exact (p q : ℕ) (hq : 0 < q) (mcopy : List Bool) (v : ℕ)
    (rest outRev : List Bool) :
    ∃ t : ℕ, Nonempty (EvalsToInTime (truncTM p q hq).step
      ⟨some .copyNatTag, initS hq, mkTStk (encNat v ++ rest) [] outRev [] [] [] [] mcopy⟩
      (some ⟨some .copyLitStart, initS hq,
        mkTStk rest [] ((encNat v).reverse ++ outRev) [] [] [] [] mcopy⟩)
      t) := by
  have h1 := eval_copyNat_bits p q hq mcopy (Nat.bits v) (false :: false :: rest) outRev
  have hs1 : (truncTM p q hq).step
      ⟨some .copyNatTag, initS hq,
        mkTStk (false :: false :: rest) []
          (((Nat.bits v).flatMap (fun b => [true, b])).reverse ++ outRev) [] [] [] [] mcopy⟩ =
      some ⟨some .copyNatEnd, initS hq,
        mkTStk (false :: rest) []
          (false :: (((Nat.bits v).flatMap (fun b => [true, b])).reverse ++ outRev))
          [] [] [] [] mcopy⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have hs2 : (truncTM p q hq).step
      ⟨some .copyNatEnd, initS hq,
        mkTStk (false :: rest) []
          (false :: (((Nat.bits v).flatMap (fun b => [true, b])).reverse ++ outRev))
          [] [] [] [] mcopy⟩ =
      some ⟨some .copyLitStart, initS hq,
        mkTStk rest []
          (false :: false :: (((Nat.bits v).flatMap (fun b => [true, b])).reverse ++ outRev))
          [] [] [] [] mcopy⟩ := by
    rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
  have h2 := evalsToInTime_step hs1 (evalsToInTime_step hs2 (EvalsToInTime.refl _ _))
  refine ⟨2 * (Nat.bits v).length + 2, ⟨?_⟩⟩
  have hcat : encNat v ++ rest = (Nat.bits v).flatMap (fun b => [true, b]) ++ (false :: false :: rest) := by
    simp [encNat, List.append_assoc]
  have hrev : false :: false :: (((Nat.bits v).flatMap (fun b => [true, b])).reverse ++ outRev) =
      (encNat v).reverse ++ outRev := by
    simp [encNat]
  rw [hcat, ← hrev]
  exact evalsToInTime_trans h1 h2

lemma eval_copyLits_exact (p q : ℕ) (hq : 0 < q) :
    ∀ (lits : List (Bool × ℕ)) (rest outRev : List Bool),
      ∃ t : ℕ, Nonempty (EvalsToInTime (truncTM p q hq).step
        ⟨some .copyLitStart, initS hq,
          mkTStk (lits.flatMap (fun x => x.1 :: encNat x.2) ++ rest) [] outRev [] [] [] []
            (List.replicate lits.length true)⟩
        (some ⟨some .drainInp, initS hq,
          mkTStk rest [] ((lits.flatMap (fun x => x.1 :: encNat x.2)).reverse ++ outRev)
            [] [] [] [] []⟩)
        t) := by
  intro lits
  induction lits with
  | nil =>
      intro rest outRev
      have hs : (truncTM p q hq).step
          ⟨some .copyLitStart, initS hq, mkTStk rest [] outRev [] [] [] [] []⟩ =
          some ⟨some .drainInp, initS hq, mkTStk rest [] outRev [] [] [] [] []⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS]; rfl
      refine ⟨1, ⟨?_⟩⟩
      rw [List.flatMap_nil, List.nil_append, List.reverse_nil, List.nil_append, List.length_nil]
      exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
  | cons lit lits ih =>
      intro rest outRev
      rcases lit with ⟨sgn, v⟩
      have hs : (truncTM p q hq).step
          ⟨some .copyLitStart, initS hq,
            mkTStk (sgn :: (encNat v ++ (lits.flatMap (fun x => x.1 :: encNat x.2) ++ rest)))
              [] outRev [] [] [] [] (List.replicate (lits.length + 1) true)⟩ =
          some ⟨some .copyNatTag, initS hq,
            mkTStk (encNat v ++ (lits.flatMap (fun x => x.1 :: encNat x.2) ++ rest))
              [] (sgn :: outRev) [] [] [] [] (List.replicate lits.length true)⟩ := by
        rw [truncTM_step]; simp [truncStmt, TM2.stepAux, initS, List.replicate_succ]; rfl
      obtain ⟨t1, ⟨h1⟩⟩ := eval_copyNat_exact p q hq (List.replicate lits.length true) v
        (lits.flatMap (fun x => x.1 :: encNat x.2) ++ rest) (sgn :: outRev)
      obtain ⟨t2, ⟨h2⟩⟩ := ih rest ((encNat v).reverse ++ (sgn :: outRev))
      refine ⟨(t1 + 1) + t2, ⟨?_⟩⟩
      have hchain := evalsToInTime_trans (evalsToInTime_step hs h1) h2
      have hcat : ((sgn, v) :: lits).flatMap (fun x => x.1 :: encNat x.2) ++ rest =
          sgn :: (encNat v ++ (lits.flatMap (fun x => x.1 :: encNat x.2) ++ rest)) := by
        simp [List.append_assoc]
      have hrev : (lits.flatMap (fun x => x.1 :: encNat x.2)).reverse ++
          ((encNat v).reverse ++ (sgn :: outRev)) =
          (((sgn, v) :: lits).flatMap (fun x => x.1 :: encNat x.2)).reverse ++ outRev := by
        simp [List.append_assoc]
      rw [hcat, List.length_cons, ← hrev]
      exact hchain

lemma finRange_take_eq {m M : ℕ} (le : m ≤ M) :
    (List.finRange M).take m = (List.finRange m).map (Fin.castLE le) := by
  apply List.ext_getElem
  · simp [le]
  · intro i h1 h2
    simp

def flatLits {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) : List (Bool × ℕ) :=
  (List.finRange m).flatMap (fun j => (List.finRange 3).map (fun k => ((I j k).2, (I j k).1.val)))

lemma flatLits_length {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    (flatLits I).length = 3 * m := by
  unfold flatLits
  have h : ∀ l : List (Fin m),
      (l.flatMap (fun j => (List.finRange 3).map (fun k => ((I j k).2, (I j k).1.val)))).length =
        3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [h, List.length_finRange]

lemma flatLits_encode {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    (flatLits I).flatMap (fun x => x.1 :: encNat x.2) =
      (List.finRange m).flatMap (fun j =>
        (List.finRange 3).flatMap (fun k => (I j k).2 :: encNat (I j k).1)) := by
  unfold flatLits
  rw [List.flatMap_assoc]
  congr 1

lemma clauses_split {n m M : ℕ} (le : m ≤ M) (I : Fin M → Fin 3 → Fin n × Bool) :
    ∃ rest : List Bool,
      (List.finRange M).flatMap (fun j =>
        (List.finRange 3).flatMap (fun k => (I j k).2 :: encNat (I j k).1)) =
      (flatLits (fun j : Fin m => I (Fin.castLE le j))).flatMap (fun x => x.1 :: encNat x.2) ++
        rest := by
  refine ⟨((List.finRange M).drop m).flatMap (fun j =>
    (List.finRange 3).flatMap (fun k => (I j k).2 :: encNat (I j k).1)), ?_⟩
  rw [flatLits_encode]
  conv_lhs => rw [← List.take_append_drop m (List.finRange M)]
  rw [List.flatMap_append, finRange_take_eq le, List.flatMap_map]

lemma encInst_length_ge_n {n d : ℕ} (hd : 1 ≤ d) (I : Fin (d * n) → Fin 3 → Fin n × Bool) :
    n ≤ (encInst I).length := by
  have h1 : ∀ l : List (Bool × ℕ), l.length ≤ (l.flatMap (fun x => x.1 :: encNat x.2)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  have hcl := h1 (flatLits I)
  rw [flatLits_length, flatLits_encode] at hcl
  unfold encInst
  simp only [List.length_append]
  have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n (by omega)
  omega

theorem truncFun_valid (p q d : ℕ) (hq : 0 < q) (hd : 1 ≤ d)
    (n : ℕ) (I : Fin (d * n) → Fin 3 → Fin n × Bool) (le : (p * n) / q ≤ d * n) :
    truncFun p q hq (encInst I) =
      encInst (fun j : Fin ((p * n) / q) => I (Fin.castLE le j)) := by
  let x := encInst I
  let L := x.length
  let m' := (p * n) / q
  let J : Fin m' → Fin 3 → Fin n × Bool := fun j => I (Fin.castLE le j)
  have hnL : n ≤ L := encInst_length_ge_n hd I
  obtain ⟨rest, hsplit⟩ := clauses_split le I
  have hx_eq : x = encNat n ++ (encNat (d * n) ++
      ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest)) := by
    dsimp only [x]
    unfold encInst
    rw [hsplit, List.append_assoc]
  have hp0a := eval_countCopy p q hq x [] 0
  simp only [List.append_nil, Nat.add_zero] at hp0a
  have hp0b := eval_restoreInp p q hq x.reverse [] L
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp0b
  obtain ⟨t1, ⟨hp1⟩⟩ := eval_parseN_exact p q hq (List.replicate L true) n
    (encNat (d * n) ++ ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest))
  rw [← hx_eq] at hp1
  have hp2 := eval_b2uLoop p q hq
    (encNat (d * n) ++ ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest))
    (encNat n).reverse L (Nat.bits n).reverse 0 L (Nat.zero_add L)
  have hcap : capBits L 0 (Nat.bits n).reverse = n := by
    rw [capBits_eq_foldl L (Nat.bits n).reverse 0 (by rw [foldl_rev_bits]; exact hnL),
      foldl_rev_bits]
  rw [hcap] at hp2
  have hp3a := eval_mulP p q hq
    (encNat (d * n) ++ ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest))
    (encNat n).reverse n 0
  simp only [Nat.add_zero] at hp3a
  have hp3b := eval_divQ p q hq
    (encNat (d * n) ++ ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest))
    (encNat n).reverse (n * p) ⟨0, hq⟩ 0
  simp only [Nat.zero_add, Nat.mul_zero] at hp3b
  have hcomm : (n * p) / q = m' := by rw [Nat.mul_comm]
  rw [hcomm] at hp3b
  have hp4 := eval_encM p q hq
    (encNat (d * n) ++ ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest))
    (List.replicate (3 * m') true) m' (encNat n).reverse
  obtain ⟨t5, ⟨hp5⟩⟩ := eval_skipM_exact p q hq
    ((encNat m').reverse ++ (encNat n).reverse) (List.replicate (3 * m') true)
    (d * n) ((flatLits J).flatMap (fun a => a.1 :: encNat a.2) ++ rest)
  obtain ⟨t6, ⟨hp6⟩⟩ := eval_copyLits_exact p q hq (flatLits J) rest
    ((encNat m').reverse ++ (encNat n).reverse)
  rw [flatLits_length J] at hp6
  have hp7a := eval_drainInp p q hq
    (((flatLits J).flatMap (fun a => a.1 :: encNat a.2)).reverse ++
      ((encNat m').reverse ++ (encNat n).reverse)) rest
  have hp7b := eval_revOut p q hq
    (((flatLits J).flatMap (fun a => a.1 :: encNat a.2)).reverse ++
      ((encNat m').reverse ++ (encNat n).reverse)) []
  simp only [List.append_nil] at hp7b
  have hout_eq :
      ((((flatLits J).flatMap (fun a => a.1 :: encNat a.2)).reverse ++
        ((encNat m').reverse ++ (encNat n).reverse))).reverse = encInst J := by
    simp only [List.reverse_append, List.reverse_reverse, encInst, flatLits_encode,
      List.append_assoc]
  rw [hout_eq] at hp7b
  have hchain := evalsToInTime_trans
    (evalsToInTime_trans
      (evalsToInTime_trans
        (evalsToInTime_trans
          (evalsToInTime_trans
            (evalsToInTime_trans
              (evalsToInTime_trans
                (evalsToInTime_trans
                  (evalsToInTime_trans hp0a hp0b) hp1) hp2) hp3a) hp3b) hp4) hp5) hp6)
    (evalsToInTime_trans hp7a hp7b)
  simp only [List.replicate_zero] at hchain
  rw [← initList_truncTM] at hchain
  have ⟨hspec⟩ := Classical.choose_spec (truncTM_halts_in_poly_time p q hq x)
  have hdet := evalsToInTime_det hspec hchain rfl rfl
  rw [haltList_truncTM, haltList_truncTM] at hdet
  exact congrArg (fun c => c.stk .out) hdet

lemma rat_floor_mul_nat {δ : ℚ} (hδ : 0 < δ) (n : ℕ) :
    ⌊δ * (n : ℚ)⌋.toNat = (δ.num.toNat * n) / δ.den := by
  have hnum_pos : 0 < δ.num := Rat.num_pos.mpr hδ
  have hnum_eq : ((δ.num.toNat : ℕ) : ℚ) = (δ.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hδ_eq : δ = ((δ.num.toNat : ℕ) : ℚ) / (δ.den : ℚ) := by
    rw [hnum_eq, Rat.num_div_den]
  rw [Int.floor_toNat]
  conv_lhs => rw [hδ_eq]
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

end TruncMachine

end OPG3SATR2H1

theorem OMA.solution :
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H1 := by
  intro δ d hδ hd f ⟨hf⟩
  have hd1 : 1 ≤ d := by
    have : (0 : ℚ) < (d : ℚ) := lt_of_lt_of_le hδ hd
    exact_mod_cast (show 0 < d by exact_mod_cast this)
  let p := δ.num.toNat
  let q := δ.den
  have hq : 0 < q := δ.den_pos
  refine ⟨f ∘ OPG3SATR2H1.truncFun p q hq,
    OPG3SATR2H1.comp_poly_bool (OPG3SATR2H1.truncComputable p q hq) hf, ?_⟩
  intro n I le
  have hfloor : ⌊δ * (n : ℚ)⌋.toNat = (p * n) / q := OPG3SATR2H1.rat_floor_mul_nat hδ n
  change f (OPG3SATR2H1.truncFun p q hq _) = _
  have hle' : (p * n) / q ≤ d * n := hfloor ▸ le
  rw [OPG3SATR2H1.truncFun_valid p q d hq hd1 n I hle']
  congr 1
  revert le hle'
  rw [hfloor]
  intro le hle'
  rfl
