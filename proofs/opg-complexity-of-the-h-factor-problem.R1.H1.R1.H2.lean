import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1

-- Credit: @dywsy21
-- Polynomial-time composition adapted to a nonempty intermediate alphabet.
open Computability StateTransition Turing

namespace Turing

section Helpers

/-- Monotonicity of polynomial evaluation over `ℕ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L30 (via LTS Wiki)
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Advancing a single deterministic step inside `EvalsToInTime`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L40 (via LTS Wiki)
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

/-- Weakening the time bound in `EvalsToInTime`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L52 (via LTS Wiki)
def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

/-- Iterating `flip bind f` on `none` always stays `none`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L59 (via LTS Wiki)
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section OutputLengthBound

/-- Maximum number of `push` instructions executed along any branch of a `TM2.Stmt`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L71 (via LTS Wiki)
def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L81 (via LTS Wiki)
lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

/-- Uniform per-step push bound of a `FinTM2` across all finitely many labels `tm.Λ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L120 (via LTS Wiki)
def FinTM2.maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L124 (via LTS Wiki)
lemma FinTM2.stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tm.maxPushes := by
  unfold FinTM2.maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L129 (via LTS Wiki)
lemma FinTM2.iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tm.maxPushes
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      simp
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
          have hmax := tm.stmtMaxPushes_le_maxPushes l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tm.maxPushes := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tm.maxPushes :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tm.maxPushes + steps * tm.maxPushes :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tm.maxPushes := by
                rw [Nat.succ_mul]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L160 (via LTS Wiki)
lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

/-- Every polynomial-time `FinTM2` produces output of length at most `(Polynomial.X + h.time * Polynomial.C h.tm.maxPushes).eval |eα a|`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L175 (via LTS Wiki)
lemma TM2ComputableInPolyTime.output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (Polynomial.X + h.time * Polynomial.C h.tm.maxPushes).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := FinTM2.iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * h.tm.maxPushes ≤ h.time.eval (eα a).length * h.tm.maxPushes :=
    Nat.mul_le_mul_right _ hsteps
  simp only [ Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound
section Composition

/-- Stack index type for sequentially composing `M₁` and `M₂` with one reversal scratch stack. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L339 (via LTS Wiki)
inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

/-- Label type for sequentially composing `M₁` and `M₂`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L346 (via LTS Wiki)
inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

/-- Named alphabet family for `CompStack M₁.K M₂.K`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L354 (via LTS Wiki)
def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

/-- Embed `M₁` into the `left` side of `CompStack`/`CompLabel`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L360 (via LTS Wiki)
def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

/-- Embed `M₂` into the `right` side of `CompStack`/`CompLabel`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L372 (via LTS Wiki)
def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L383 (via LTS Wiki)
def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L390 (via LTS Wiki)
lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L404 (via LTS Wiki)
lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L418 (via LTS Wiki)
lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L424 (via LTS Wiki)
lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L453 (via LTS Wiki)
lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L482 (via LTS Wiki)
lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l)) :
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
      simp only [Function.iterate_zero_apply] at h
      cases h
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
          some (TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l))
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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L531 (via LTS Wiki)
lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l)) :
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
      simp only [Function.iterate_zero_apply] at h
      cases h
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
          some (TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l))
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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L580 (via LTS Wiki)
abbrev fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L594 (via LTS Wiki)
abbrev fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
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

/- **Composition of Polynomial-Time Multi-Stack Turing Machines**
(discharging Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`):
if `f` is computable in polynomial time under `(eα, eβ)` and `g` is computable in polynomial time
under `(eβ, eγ)`, then `g ∘ f` is computable in polynomial time under `(eα, eγ)`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fbc30a57e054be4934bfcb05dc429a075a6f32b/proofs/ComplexityTheory.P_ne_NP.R6.H2.R1.H1.lean#L620 (via LTS Wiki)
set_option maxHeartbeats 1800000 in
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (b0 : βΓ)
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
  have : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  have : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
  have : Fintype βΓ := Fintype.ofEquiv (M₂.Γ M₂.k₀) h2.inputAlphabet
  have : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  have : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ βΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option βΓ × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD b0)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD b0))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List βΓ),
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
          congr 1
          congr 1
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
          congr 1
          congr 1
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
  have hrev2 : ∀ (xs acc : List βΓ),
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
          congr 1
          congr 1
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
          congr 1
          congr 1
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
  let P : Polynomial ℕ := Polynomial.X + h1.time * Polynomial.C h1.tm.maxPushes
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * P + Polynomial.C 3 + h2.time.comp P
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
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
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
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ P.eval n := h1.output_length_le_outputPoly a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp P).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩
end Composition

end Turing

open OMA.S_opg_complexity_of_the_h_factor_problem

namespace GraphPadding

abbrev A := Computability.Γ'
abbrev Word := List A

def block (G : GraphInput) (m : ℕ) (j : Bool) :
    (Fin G.order ⊕ Fin m) → (Fin G.order ⊕ Fin m) → Bool
  | .inl x, .inl y => G.adjacency x y
  | .inr _, .inr _ => false
  | _, _ => j

def pad (G : GraphInput) (m : ℕ) (j : Bool) : GraphInput where
  order := G.order + m
  adjacency x y := block G m j (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)
  symmetric x y := by
    cases finSumFinEquiv.symm x <;> cases finSumFinEquiv.symm y <;>
      first | rfl | apply G.symmetric
  loopless x := by
    cases finSumFinEquiv.symm x
    · apply G.loopless
    · exact Bool.false_ne_true

def rows (G : GraphInput) : List Word :=
  List.ofFn fun u : Fin G.order => List.ofFn fun v : Fin G.order => Γ'.bit (G.adjacency u v)

def fill (n : ℕ) (b : Bool) : Word := List.replicate n (Γ'.bit b)

def matrix (xs : List Word) (n m : ℕ) (j : Bool) : Word :=
  (xs.map fun row => row ++ fill m j).flatten ++
    (List.replicate m (fill n j ++ fill m false)).flatten

lemma pad_encoding (G : GraphInput) (m : ℕ) (j : Bool) :
    encodeGraph (pad G m j) =
      OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat (G.order + m) ++
        matrix (rows G) G.order m j := by
  unfold encodeGraph matrix rows pad
  have left (x : Fin G.order) :
      (finSumFinEquiv (m := G.order) (n := m)).symm (Fin.castLE (Nat.le_add_right _ _) x) =
        Sum.inl x := finSumFinEquiv_symm_apply_castAdd x
  simp only [List.ofFn_add, left,
    finSumFinEquiv_symm_apply_natAdd, block, List.flatten_append,
    List.ofFn_const, List.map_ofFn, Function.comp_def, fill]

lemma rows_size (G : GraphInput) : (rows G).length = G.order := List.length_ofFn

lemma row_size (G : GraphInput) : ∀ row ∈ rows G, row.length = G.order := by
  simp [rows]

lemma pad_spec (G : GraphInput) (m : ℕ) (j : Bool) :
    ∃ e : (Fin G.order ⊕ Fin m) ≃ Fin (pad G m j).order,
      (∀ x y, (pad G m j).graph.Adj (e (.inl x)) (e (.inl y)) ↔ G.graph.Adj x y) ∧
      (∀ x i, (pad G m j).graph.Adj (e (.inl x)) (e (.inr i)) ↔ j = true) ∧
      (∀ i k, ¬ (pad G m j).graph.Adj (e (.inr i)) (e (.inr k))) := by
  have h (x y : Fin G.order ⊕ Fin m) :
      (pad G m j).adjacency (finSumFinEquiv x) (finSumFinEquiv y) = block G m j x y :=
    congrArg₂ (block G m j) (finSumFinEquiv.symm_apply_apply x)
      (finSumFinEquiv.symm_apply_apply y)
  exact ⟨finSumFinEquiv,
    fun x y => iff_of_eq (congrArg (· = true) (h (.inl x) (.inl y))),
    fun x i => iff_of_eq (congrArg (· = true) (h (.inl x) (.inr i))),
    fun i k ht => Bool.false_ne_true ((h (.inr i) (.inr k)).symm.trans ht)⟩

/- The input and output headers are little-endian. The scan reverses the
   digits, so doubling and adding a bit starts with the high bit. Unary
   counters suffice here because the input contains a full square matrix.
   P.skip is the divisor minus one. -/
structure Params where
  a : ℕ
  b : ℕ
  skip : ℕ
  join : Bool

def Params.extra (P : Params) (n : ℕ) := P.a * (n + P.b) / (P.skip + 1)

inductive Tape
  | input | acc | digits | x | y | z | oldRows | newRows | left | right
  deriving DecidableEq

instance : Fintype Tape where
  elems := {.input, .acc, .digits, .x, .y, .z, .oldRows, .newRows, .left, .right}
  complete := by intro k; cases k <;> simp

inductive PC
  | scan | test | twice | restore | expand | divide | binary | pairs | unhalf
  | old | fresh | cols (oldRow : Bool) | back (oldRow : Bool)
  | extra (oldRow : Bool) | again (oldRow : Bool)
  | cleanL | cleanR | turn | done
  deriving Fintype

abbrev Instr := TM2.Stmt (fun _ : Tape => A) PC (Option A)
abbrev Config := TM2.Cfg (fun _ : Tape => A) PC (Option A)

def go (l : PC) : Instr := .load (fun _ => none) (.goto fun _ => l)

def put (k : Tape) (s : A) (q : Instr) : Instr := .push k (fun _ => s) q

def takeOne (k : Tape) (yes no : Instr) : Instr :=
  .pop k (fun _ b => b) (.branch Option.isSome yes no)

def more (k : Tape) (yes no : Instr) : Instr :=
  .peek k (fun _ b => b) (.branch Option.isSome yes no)

def pushN : ℕ → Instr → Instr
  | 0, q => q
  | n + 1, q => put .y .blank (pushN n q)

def skipN : ℕ → Instr → Instr
  | 0, q => q
  | n + 1, q => .pop .y (fun s _ => s) (skipN n q)

def dispatch (P : Params) : PC → Instr
  | .scan => .pop .input (fun _ b => b)
      (.branch (fun b => b == some .comma) (go .test)
        (.push .digits (fun s => s.getD .blank) (go .scan)))
  | .test => more .digits (go .twice) (pushN (P.a * P.b) (go .expand))
  | .twice => takeOne .x (put .y .blank (put .y .blank (go .twice)))
      (.pop .digits (fun _ b => b) (.branch (fun b => b == some (.bit true))
        (put .x .blank (go .restore)) (go .restore)))
  | .restore => takeOne .y (put .x .blank (go .restore)) (go .test)
  | .expand => takeOne .x (put .oldRows .blank (put .left .blank
      (put .z .blank (pushN P.a (go .expand))))) (go .divide)
  | .divide => skipN P.skip (takeOne .y (put .newRows .blank
      (put .right .blank (put .z .blank (go .divide)))) (go .binary))
  | .binary => more .z (go .pairs) (put .acc .comma (go .old))
  | .pairs => takeOne .z
      (takeOne .z (put .x .blank (go .pairs)) (put .acc (.bit true) (go .unhalf)))
      (put .acc (.bit false) (go .unhalf))
  | .unhalf => takeOne .x (put .z .blank (go .unhalf)) (go .binary)
  | .old => takeOne .oldRows (go (.cols true)) (go .fresh)
  | .fresh => takeOne .newRows (go (.cols false)) (go .cleanL)
  | .cols oldRow => takeOne .left (put .x .blank
      (if oldRow then .pop .input (fun _ b => b)
        (.push .acc (fun s => s.getD .blank) (go (.cols true)))
       else put .acc (.bit P.join) (go (.cols false)))) (go (.back oldRow))
  | .back oldRow => takeOne .x (put .left .blank (go (.back oldRow))) (go (.extra oldRow))
  | .extra oldRow => takeOne .right (put .x .blank
      (put .acc (.bit (oldRow && P.join)) (go (.extra oldRow)))) (go (.again oldRow))
  | .again oldRow => takeOne .x (put .right .blank (go (.again oldRow)))
      (go (if oldRow then .old else .fresh))
  | .cleanL => takeOne .left (go .cleanL) (go .cleanR)
  | .cleanR => takeOne .right (go .cleanR) (go .turn)
  | .turn => takeOne .acc (.push .digits (fun s => s.getD .blank) (go .turn)) (go .done)
  | .done => .halt

def machine (P : Params) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .digits
  Γ _ := A
  Λ := PC
  main := .scan
  σ := Option A
  initialState := none
  m := dispatch P

def unary : ℕ → Word
  | 0 => []
  | n + 1 => .blank :: unary n

def storeOf (i o s : Word) (x y z r q u v : ℕ) : Tape → Word
  | .input => i
  | .acc => o
  | .digits => s
  | .x => unary x
  | .y => unary y
  | .z => unary z
  | .oldRows => unary r
  | .newRows => unary q
  | .left => unary u
  | .right => unary v

def atPC (l : PC) (i o s : Word) (x y z r q u v : ℕ) : Config :=
  ⟨some l, none, storeOf i o s x y z r q u v⟩

def Runs (P : Params) (c c' : Config) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step (dispatch P)))^[n] (some c) = some c'

variable {P : Params} {c c' c'' : Config} {t t' : ℕ}

lemma Runs.trans (h : Runs P c c' t) (g : Runs P c' c'' t') : Runs P c c'' (t + t') := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, hg⟩ := g
  exact ⟨m+n, by omega, by rw [Function.iterate_add_apply, he, hg]⟩

lemma Runs.mono (h : Runs P c c' t) (le : t ≤ t') : Runs P c c' t' := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans le, he⟩

lemma oneStep {l : PC} {i o s : Word} {x y z r q u v : ℕ}
    (hl : (TM2.stepAux (dispatch P l) none (storeOf i o s x y z r q u v)).l = c'.l)
    (hv : (TM2.stepAux (dispatch P l) none (storeOf i o s x y z r q u v)).var = c'.var)
    (hs : ∀ k, (TM2.stepAux (dispatch P l) none (storeOf i o s x y z r q u v)).stk k =
      c'.stk k) : Runs P (atPC l i o s x y z r q u v) c' 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux (dispatch P l) none (storeOf i o s x y z r q u v)) = some c'
  have h : ∀ a b : Config, a.l = b.l → a.var = b.var → a.stk = b.stk → a = b := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl
    rfl
  exact congrArg some (h _ _ hl hv (funext hs))

variable (P : Params)

lemma scan (bs : List Bool) (i s : Word) :
    Runs P (atPC .scan (bs.map Γ'.bit ++ .comma :: i) [] s 0 0 0 0 0 0 0)
      (atPC .test i [] ((bs.map Γ'.bit).reverse ++ s) 0 0 0 0 0 0 0) (bs.length + 1) := by
  induction bs generalizing s with
  | nil =>
    apply oneStep <;> try rfl
    intro k
    cases k <;> rfl
  | cons b bs ih =>
    have h : Runs P (atPC .scan ((b :: bs).map Γ'.bit ++ .comma :: i) [] s 0 0 0 0 0 0 0)
        (atPC .scan (bs.map Γ'.bit ++ .comma :: i) [] (.bit b :: s) 0 0 0 0 0 0 0) 1 := by
      apply oneStep <;> try rfl
      intro k
      cases k <;> rfl
    simpa [Nat.add_comm 1] using h.trans (ih (.bit b :: s))

inductive ReprBits : ℕ → List Bool → Prop
  | zero : ReprBits 0 []
  | digit {n : ℕ} {bs : List Bool} (b : Bool) (tail : ReprBits n bs)
      (hp : 0 < n + n + b.toNat) : ReprBits (n + n + b.toNat) (b :: bs)

lemma repr_pos (p : PosNum) : ReprBits (p : ℕ) (Computability.encodePosNum p) := by
  induction p with
  | one => exact ReprBits.digit true .zero (by decide)
  | bit0 p ih =>
    exact ReprBits.digit false ih (by simp)
  | bit1 p ih => exact ReprBits.digit true ih (by simp)

lemma repr_nat (n : ℕ) : ReprBits n (Computability.encodeNat n) := by
  have h (p : Num) : ReprBits (p : ℕ) (Computability.encodeNum p) := by
    cases p with
    | zero => exact .zero
    | pos p => exact repr_pos p
  have g := h (n : Num)
  rw [Num.to_of_nat] at g
  exact g

lemma ReprBits.len {n : ℕ} {bs : List Bool} (h : ReprBits n bs) : bs.length ≤ n := by
  induction h with
  | zero => exact le_rfl
  | digit b _ hp ih => rw [List.length_cons]; omega

lemma Runs.refl (c : Config) : Runs P c c 0 := ⟨0, le_rfl, rfl⟩

lemma restore (i s : Word) (x y : ℕ) :
    Runs P (atPC .restore i [] s x y 0 0 0 0 0)
      (atPC .test i [] s (x+y) 0 0 0 0 0 0) (y+1) := by
  induction y generalizing x with
  | zero =>
    apply oneStep <;> try rfl
    intro k
    cases k <;> rfl
  | succ y ih =>
    have h : Runs P (atPC .restore i [] s x (y+1) 0 0 0 0 0)
        (atPC .restore i [] s (x+1) y 0 0 0 0 0) 1 := by
      apply oneStep <;> try rfl
      intro k
      cases k <;> rfl
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x+1))

lemma twice (i s : Word) (b : Bool) (x y : ℕ) :
    Runs P (atPC .twice i [] (.bit b :: s) x y 0 0 0 0 0)
      (atPC .restore i [] s b.toNat (y+x+x) 0 0 0 0 0) (x+1) := by
  induction x generalizing y with
  | zero =>
    cases b <;> apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
    have h : Runs P (atPC .twice i [] (.bit b :: s) (x+1) y 0 0 0 0 0)
        (atPC .twice i [] (.bit b :: s) x (y+2) 0 0 0 0 0) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    have he := h.trans (ih (y+2))
    rw [show y+2+x+x = y+(x+1)+(x+1) by omega, Nat.add_comm 1] at he
    exact he

lemma decode {n : ℕ} {bs : List Bool} (hb : ReprBits n bs) (i s : Word) :
    Runs P (atPC .test i [] ((bs.map Γ'.bit).reverse ++ s) 0 0 0 0 0 0 0)
      (atPC .test i [] s n 0 0 0 0 0 0) (6*n) := by
  induction hb generalizing s with
  | zero => exact Runs.refl P _
  | @digit n bs b _ hp ih =>
    have h : Runs P (atPC .test i [] (.bit b :: s) n 0 0 0 0 0 0)
        (atPC .twice i [] (.bit b :: s) n 0 0 0 0 0 0) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    have he := (((ih (.bit b :: s)).trans h).trans (twice P i s b n 0)).trans
      (restore P i s b.toNat (0+n+n))
    rw [show b.toNat + (0+n+n) = n+n+b.toNat by omega] at he
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact he.mono (by omega)

abbrev header := OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat

lemma readOrder (n : ℕ) (i : Word) :
    Runs P (atPC .scan (header n ++ i) [] [] 0 0 0 0 0 0 0)
      (atPC .test i [] [] n 0 0 0 0 0 0) (7*n+1) := by
  have hb := repr_nat n
  have he := (scan P (Computability.encodeNat n) i []).trans (decode P hb i [])
  have := hb.len
  unfold header OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat
  rw [List.append_assoc]
  exact he.mono (by omega)

/- Each of the following two instruction sequences has constant length for
   the fixed parameters. Their correctness does not depend on those lengths. -/
lemma pushMany (l : PC) (a : ℕ) (st : Option A) (i o s : Word) (x y z r q u v : ℕ) :
    TM2.stepAux (pushN a (go l)) st (storeOf i o s x y z r q u v) =
      atPC l i o s x (y+a) z r q u v := by
  induction a generalizing y with
  | zero => rfl
  | succ a ih =>
    change TM2.stepAux (pushN a (go l)) st
      (Function.update (storeOf i o s x y z r q u v) .y (.blank :: unary y)) = _
    have hu : Function.update (storeOf i o s x y z r q u v) Tape.y (.blank :: unary y) =
        storeOf i o s x (y+1) z r q u v := by funext k; cases k <;> rfl
    rw [hu, ih, show y+1+a = y+(a+1) by omega]

lemma skipMany (cmd : Instr) (d : ℕ) (i o s : Word) (x y z r q u v : ℕ) :
    TM2.stepAux (skipN d cmd) none (storeOf i o s x y z r q u v) =
      TM2.stepAux cmd none (storeOf i o s x (y-d) z r q u v) := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    change TM2.stepAux (skipN d cmd) none
      (Function.update (storeOf i o s x y z r q u v) .y (unary y).tail) = _
    have hu : Function.update (storeOf i o s x y z r q u v) Tape.y (unary y).tail =
        storeOf i o s x (y-1) z r q u v := by
      funext k
      cases y <;> cases k <;> rfl
    rw [hu, ih, show y-1-d = y-(d+1) by omega]

lemma startExpand (n : ℕ) (i : Word) :
    Runs P (atPC .test i [] [] n 0 0 0 0 0 0)
      (atPC .expand i [] [] n (P.a*P.b) 0 0 0 0 0) 1 := by
  refine ⟨1, le_rfl, congrArg some ?_⟩
  change TM2.stepAux (pushN (P.a*P.b) (go .expand)) none (storeOf i [] [] n 0 0 0 0 0 0) = _
  rw [pushMany, Nat.zero_add]

lemma expandStep (i : Word) (x y z : ℕ) :
    Runs P (atPC .expand i [] [] (x+1) y z z 0 z 0)
      (atPC .expand i [] [] x (y+P.a) (z+1) (z+1) 0 (z+1) 0) 1 := by
  refine ⟨1, le_rfl, congrArg some ?_⟩
  let S := Function.update (storeOf i [] [] (x+1) y z z 0 z 0) Tape.x (unary x)
  let B := Function.update S Tape.oldRows (unary (z+1))
  let C := Function.update B Tape.left (unary (z+1))
  let D := Function.update C Tape.z (unary (z+1))
  change TM2.stepAux (pushN P.a (go .expand)) (some .blank) D = _
  have hd : D = storeOf i [] [] x y (z+1) (z+1) 0 (z+1) 0 := by
    funext k
    cases k <;> rfl
  rw [hd, pushMany]

lemma expand (i : Word) (x y z : ℕ) :
    Runs P (atPC .expand i [] [] x y z z 0 z 0)
      (atPC .divide i [] [] 0 (y+P.a*x) (z+x) (z+x) 0 (z+x) 0) (x+1) := by
  induction x generalizing y z with
  | zero =>
    rw [Nat.mul_zero]
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
    have he := (expandStep P i x y z).trans (ih (y+P.a) (z+1))
    rw [Nat.mul_succ, show y + (P.a*x + P.a) = y + P.a + P.a*x by omega,
      show z+(x+1) = z+1+x by omega]
    rwa [Nat.add_comm 1] at he

lemma divideEnd (i : Word) (n m e : ℕ) (he : e < P.skip+1) :
    Runs P (atPC .divide i [] [] 0 e (n+m) n m n m)
      (atPC .binary i [] [] 0 0 (n+m) n m n m) 1 := by
  apply oneStep <;> simp only [dispatch, skipMany, show e-P.skip = 0 by omega] <;>
    first | rfl | (intro k; cases k <;> rfl)

lemma divideStep (i : Word) (n m y : ℕ) :
    Runs P (atPC .divide i [] [] 0 (y+(P.skip+1)) (n+m) n m n m)
      (atPC .divide i [] [] 0 y (n+(m+1)) n (m+1) n (m+1)) 1 := by
  apply oneStep <;>
    simp only [dispatch, skipMany, show y+(P.skip+1)-P.skip = y+1 by omega] <;>
    first | rfl | (intro k; cases k <;> rfl)

lemma divide (i : Word) (n m k e : ℕ) (he : e < P.skip+1) :
    Runs P (atPC .divide i [] [] 0 (e+(P.skip+1)*k) (n+m) n m n m)
      (atPC .binary i [] [] 0 0 (n+(m+k)) n (m+k) n (m+k)) (k+1) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.mul_zero]
    exact divideEnd P i n m e he
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc e, show m+(k+1) = m+1+k by omega]
    have h := (divideStep P i n m (e+(P.skip+1)*k)).trans (ih (m+1))
    rwa [Nat.add_comm 1] at h

lemma arithmetic (i : Word) (n : ℕ) :
    Runs P (atPC .scan (header n ++ i) [] [] 0 0 0 0 0 0 0)
      (atPC .binary i [] [] 0 0 (n+P.extra n) n (P.extra n) n (P.extra n))
      (8*n+P.extra n+4) := by
  have h := ((readOrder P n i).trans (startExpand P n i)).trans (expand P i n (P.a*P.b) 0)
  rw [Nat.zero_add, Nat.add_comm (P.a * P.b), ← Nat.mul_add] at h
  have g := divide P i n 0 (P.extra n) (P.a * (n + P.b) % (P.skip+1))
    (Nat.mod_lt _ (Nat.succ_pos _))
  unfold Params.extra at g
  rw [Nat.mod_add_div, Nat.zero_add] at g
  exact (h.trans g).mono (by unfold Params.extra; omega)

lemma unhalf (i o : Word) (x z n m : ℕ) :
    Runs P (atPC .unhalf i o [] x 0 z n m n m)
      (atPC .binary i o [] 0 0 (z+x) n m n m) (x+1) := by
  induction x generalizing z with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
    have h : Runs P (atPC .unhalf i o [] (x+1) 0 z n m n m)
        (atPC .unhalf i o [] x 0 (z+1) n m n m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (z+1))

lemma pairs (i o : Word) (x z n m : ℕ) (b : Bool) :
    Runs P (atPC .pairs i o [] x 0 (z+z+b.toNat) n m n m)
      (atPC .unhalf i (.bit b :: o) [] (x+z) 0 0 n m n m) (z+1) := by
  induction z generalizing x with
  | zero =>
    cases b <;> apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ z ih =>
    rw [show z+1+(z+1)+b.toNat = z+z+b.toNat+2 by omega]
    have h : Runs P (atPC .pairs i o [] x 0 (z+z+b.toNat+2) n m n m)
        (atPC .pairs i o [] (x+1) 0 (z+z+b.toNat) n m n m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (x+1))

lemma beginPairs (i o : Word) (z n m : ℕ) (hz : 0 < z) :
    Runs P (atPC .binary i o [] 0 0 z n m n m)
      (atPC .pairs i o [] 0 0 z n m n m) 1 := by
  cases z with
  | zero => omega
  | succ z => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)

lemma binary {z : ℕ} {bs : List Bool} (hb : ReprBits z bs) (i o : Word) (n m : ℕ) :
    Runs P (atPC .binary i o [] 0 0 z n m n m)
      (atPC .old i (.comma :: ((bs.map Γ'.bit).reverse ++ o)) [] 0 0 0 n m n m) (6*z+1) := by
  induction hb generalizing o with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | @digit z bs b _ hp ih =>
    have h := (beginPairs P i o _ n m hp).trans (pairs P i o 0 z n m b)
    rw [Nat.zero_add] at h
    have g := h.trans (unhalf P i (.bit b :: o) z 0 n m)
    rw [Nat.zero_add] at g
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (g.trans (ih (.bit b :: o))).mono (by omega)

lemma prepare (i : Word) (n : ℕ) :
    let m := P.extra n
    Runs P (atPC .scan (header n ++ i) [] [] 0 0 0 0 0 0 0)
      (atPC .old i (header (n+m)).reverse [] 0 0 0 n m n m) (14*(n+m)+5) := by
  dsimp only
  have h := (arithmetic P i n).trans (binary P (repr_nat (n+P.extra n)) i [] n (P.extra n))
  rw [List.append_nil] at h
  unfold header OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat
  rw [List.reverse_append]
  exact h.mono (by omega)

/- At each row, the left and right counters are transferred to x and
   restored. Only the left part of an old row consumes input symbols. -/
lemma back (i o : Word) (r q x u v : ℕ) (b : Bool) :
    Runs P (atPC (.back b) i o [] x 0 0 r q u v)
      (atPC (.extra b) i o [] 0 0 0 r q (u+x) v) (x+1) := by
  induction x generalizing u with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
    have h : Runs P (atPC (.back b) i o [] (x+1) 0 0 r q u v)
        (atPC (.back b) i o [] x 0 0 r q (u+1) v) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (u+1))

lemma again (i o : Word) (r q x u v : ℕ) (b : Bool) :
    Runs P (atPC (.again b) i o [] x 0 0 r q u v)
      (atPC (if b then .old else .fresh) i o [] 0 0 0 r q u (v+x)) (x+1) := by
  induction x generalizing v with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ x ih =>
    have h : Runs P (atPC (.again b) i o [] (x+1) 0 0 r q u v)
        (atPC (.again b) i o [] x 0 0 r q u (v+1)) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.trans (ih (v+1))

lemma extraCols (i o : Word) (r q x u v : ℕ) (b : Bool) :
    Runs P (atPC (.extra b) i o [] x 0 0 r q u v)
      (atPC (.again b) i (fill v (b && P.join) ++ o) [] (x+v) 0 0 r q u 0) (v+1) := by
  induction v generalizing x o with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ v ih =>
    have h : Runs P (atPC (.extra b) i o [] x 0 0 r q u (v+1))
        (atPC (.extra b) i (.bit (b && P.join) :: o) [] (x+1) 0 0 r q u v) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1, fill, List.replicate_succ',
      List.append_assoc, List.singleton_append] using h.trans (ih _ (x+1))

lemma finishRow (i o : Word) (r q n m : ℕ) (b : Bool) :
    Runs P (atPC (.back b) i o [] n 0 0 r q 0 m)
      (atPC (if b then .old else .fresh) i (fill m (b && P.join) ++ o) [] 0 0 0 r q n m)
      (n + 2*m + 3) := by
  have h := back P i o r q n 0 m b
  rw [Nat.zero_add] at h
  have g := h.trans (extraCols P i o r q 0 n m b)
  rw [Nat.zero_add] at g
  have k := g.trans (again P i _ r q m n 0 b)
  rw [Nat.zero_add] at k
  exact k.mono (by omega)

lemma copyCols (i o row : Word) (r q x m : ℕ) :
    Runs P (atPC (.cols true) (row ++ i) o [] x 0 0 r q row.length m)
      (atPC (.back true) i (row.reverse ++ o) [] (x+row.length) 0 0 r q 0 m)
      (row.length+1) := by
  induction row generalizing o x with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons a row ih =>
    have h : Runs P (atPC (.cols true) ((a :: row) ++ i) o [] x 0 0 r q (row.length+1) m)
        (atPC (.cols true) (row ++ i) (a :: o) [] (x+1) 0 0 r q row.length m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.trans (ih _ (x+1))

lemma newCols (o : Word) (q x n m : ℕ) :
    Runs P (atPC (.cols false) [] o [] x 0 0 0 q n m)
      (atPC (.back false) [] (fill n P.join ++ o) [] (x+n) 0 0 0 q 0 m) (n+1) := by
  induction n generalizing o x with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ n ih =>
    have h : Runs P (atPC (.cols false) [] o [] x 0 0 0 q (n+1) m)
        (atPC (.cols false) [] (.bit P.join :: o) [] (x+1) 0 0 0 q n m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_assoc, Nat.add_comm 1, fill, List.replicate_succ',
      List.append_assoc, List.singleton_append] using h.trans (ih _ (x+1))

lemma oldRow (i o row : Word) (r n m : ℕ) (hl : row.length = n) :
    Runs P (atPC .old (row ++ i) o [] 0 0 0 (r+1) m n m)
      (atPC .old i ((row ++ fill m P.join).reverse ++ o) [] 0 0 0 r m n m)
      (2*(n+m)+5) := by
  have h : Runs P (atPC .old (row ++ i) o [] 0 0 0 (r+1) m n m)
      (atPC (.cols true) (row ++ i) o [] 0 0 0 r m n m) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have g := copyCols P i o row r m 0 m
  rw [hl, Nat.zero_add] at g
  have k := (h.trans g).trans (finishRow P i _ r m n m true)
  simp only [Bool.true_and, if_true] at k
  simp only [List.reverse_append, fill, List.reverse_replicate, List.append_assoc]
  exact k.mono (by omega)

lemma newRow (o : Word) (q n m : ℕ) :
    Runs P (atPC .fresh [] o [] 0 0 0 0 (q+1) n m)
      (atPC .fresh [] ((fill n P.join ++ fill m false).reverse ++ o) [] 0 0 0 0 q n m)
      (2*(n+m)+5) := by
  have h : Runs P (atPC .fresh [] o [] 0 0 0 0 (q+1) n m)
      (atPC (.cols false) [] o [] 0 0 0 0 q n m) 1 := by
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  have g := newCols P o q 0 n m
  rw [Nat.zero_add] at g
  have k := (h.trans g).trans (finishRow P [] _ 0 q n m false)
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at k
  simp only [List.reverse_append, fill, List.reverse_replicate, List.append_assoc]
  exact k.mono (by omega)

lemma oldRows (o : Word) (xs : List Word) (n m : ℕ) (hl : ∀ row ∈ xs, row.length = n) :
    Runs P (atPC .old xs.flatten o [] 0 0 0 xs.length m n m)
      (atPC .fresh [] ((xs.map fun row => row ++ fill m P.join).flatten.reverse ++ o)
        [] 0 0 0 0 m n m) (xs.length*(2*(n+m)+5)+1) := by
  induction xs generalizing o with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons x xs ih =>
    have h := oldRow P xs.flatten o x xs.length n m (hl x (by simp))
    have g := h.trans (ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
    rw [List.length_cons, List.map_cons, List.flatten_cons, List.flatten_cons, List.reverse_append,
      List.append_assoc, Nat.succ_mul]
    exact g.mono (by omega)

lemma newRows (o : Word) (q n m : ℕ) :
    Runs P (atPC .fresh [] o [] 0 0 0 0 q n m)
      (atPC .cleanL [] ((List.replicate q (fill n P.join ++ fill m false)).flatten.reverse ++ o)
        [] 0 0 0 0 0 n m) (q*(2*(n+m)+5)+1) := by
  induction q generalizing o with
  | zero =>
    rw [Nat.zero_mul]
    apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ q ih =>
    have g := (newRow P o q n m).trans (ih _)
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, List.append_assoc,
      Nat.succ_mul]
    exact g.mono (by omega)

lemma writeMatrix (o : Word) (xs : List Word) (n m : ℕ)
    (hn : xs.length = n) (hl : ∀ row ∈ xs, row.length = n) :
    Runs P (atPC .old xs.flatten o [] 0 0 0 n m n m)
      (atPC .cleanL [] ((matrix xs n m P.join).reverse ++ o) [] 0 0 0 0 0 n m)
      ((n+m)*(2*(n+m)+5)+2) := by
  have h := oldRows P o xs n m hl
  rw [hn] at h
  have g := h.trans (newRows P _ m n m)
  rw [matrix, List.reverse_append, List.append_assoc, Nat.add_mul]
  exact g.mono (by omega)

lemma cleanLeft (o : Word) (n m : ℕ) :
    Runs P (atPC .cleanL [] o [] 0 0 0 0 0 n m)
      (atPC .cleanR [] o [] 0 0 0 0 0 0 m) (n+1) := by
  induction n with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ n ih =>
    have h : Runs P (atPC .cleanL [] o [] 0 0 0 0 0 (n+1) m)
        (atPC .cleanL [] o [] 0 0 0 0 0 n m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_comm 1] using h.trans ih

lemma cleanRight (o : Word) (m : ℕ) :
    Runs P (atPC .cleanR [] o [] 0 0 0 0 0 0 m)
      (atPC .turn [] o [] 0 0 0 0 0 0 0) (m+1) := by
  induction m with
  | zero => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | succ m ih =>
    have h : Runs P (atPC .cleanR [] o [] 0 0 0 0 0 0 (m+1))
        (atPC .cleanR [] o [] 0 0 0 0 0 0 m) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_comm 1] using h.trans ih

lemma turn (o s : Word) :
    Runs P (atPC .turn [] o s 0 0 0 0 0 0 0)
      (atPC .done [] [] (o.reverse ++ s) 0 0 0 0 0 0 0) (o.length+1) := by
  induction o generalizing s with
  | nil => apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
  | cons a o ih =>
    have h : Runs P (atPC .turn [] (a :: o) s 0 0 0 0 0 0 0)
        (atPC .turn [] o (a :: s) 0 0 0 0 0 0 0) 1 := by
      apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)
    simpa only [Nat.add_comm 1, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.trans (ih _)

lemma halt (o : Word) :
    Runs P (atPC .done [] [] o 0 0 0 0 0 0 0) (haltList (machine P) o) 1 := by
  apply oneStep <;> first | rfl | (intro k; cases k <;> rfl)

lemma initEq (i : Word) :
    initList (machine P) i = atPC .scan i [] [] 0 0 0 0 0 0 0 := by
  unfold initList atPC
  congr 1
  funext k
  cases k <;> rfl

lemma finish (o : Word) (n m : ℕ) :
    Runs P (atPC .cleanL [] o.reverse [] 0 0 0 0 0 n m)
      (haltList (machine P) o) (n+m+o.length+4) := by
  have h := (cleanLeft P o.reverse n m).trans (cleanRight P o.reverse m)
  have g := h.trans (turn P o.reverse [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at g
  exact (g.trans (halt P o)).mono (by omega)

lemma squareLength (xs : List Word) (n : ℕ) (hl : ∀ row ∈ xs, row.length = n) :
    xs.flatten.length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, hl x (by simp),
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

lemma graphLength (G : GraphInput) :
    (encodeGraph G).length =
      (Computability.encodeNat G.order).length + 1 + G.order*G.order := by
  change (header G.order ++ (rows G).flatten).length = _
  rw [List.length_append, squareLength _ _ (row_size G), rows_size]
  simp [header, OMA.S_opg_complexity_of_the_h_factor_problem.encodeNat]

lemma order_le (G : GraphInput) : G.order ≤ (encodeGraph G).length := by
  rw [graphLength]
  have h : G.order ≤ G.order * G.order := by
    rcases Nat.eq_zero_or_pos G.order with h | h
    · rw [h]
    · exact Nat.le_mul_of_pos_left _ h
  omega

lemma length_le (G : GraphInput) :
    (encodeGraph G).length ≤ G.order+1+G.order*G.order := by
  rw [graphLength]
  have h := (repr_nat G.order).len
  omega

def extend (G : GraphInput) := pad G (P.extra G.order) P.join

def cost (N : ℕ) := 3*(N*N) + 21*N + 12

lemma execute (G : GraphInput) :
    Runs P (initList (machine P) (encodeGraph G)) (haltList (machine P) (encodeGraph (extend P G)))
      (cost (extend P G).order) := by
  let n := G.order
  let m := P.extra n
  let N := n+m
  have h := (prepare P (rows G).flatten n).trans
    (writeMatrix P (header N).reverse (rows G) n m (rows_size G) (row_size G))
  have e : encodeGraph (extend P G) = header N ++ matrix (rows G) n m P.join :=
    pad_encoding G m P.join
  rw [← List.reverse_append, ← e] at h
  have g := h.trans (finish P (encodeGraph (extend P G)) n m)
  rw [initEq]
  apply g.mono
  have hl : (encodeGraph (extend P G)).length ≤ N+1+N*N := length_le _
  change 14*N+5 + (N*(2*N+5)+2) + (N+(encodeGraph (extend P G)).length+4) ≤ cost N
  calc
    _ ≤ 14*N+5 + (N*(2*N+5)+2) + (N+(N+1+N*N)+4) := by omega
    _ = cost N := by unfold cost; ring

lemma cost_mono {n N : ℕ} (h : n ≤ N) : cost n ≤ cost N :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul h h)) (Nat.mul_le_mul_left 21 h)) 12

open Polynomial

theorem poly : Nonempty (TM2ComputableInPolyTime encodeGraph encodeGraph (extend P)) := by
  let W : Polynomial ℕ := X + C P.a * (X + C P.b)
  let T : Polynomial ℕ := C 3 * (W * W) + C 21 * W + C 12
  have hW (G : GraphInput) : (extend P G).order ≤ W.eval (encodeGraph G).length := by
    simp only [W, eval_add, eval_X, eval_C, eval_mul]
    exact Nat.add_le_add (order_le G) ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left P.a (Nat.add_le_add_right (order_le G) P.b)))
  have out (G : GraphInput) : Nonempty (TM2OutputsInTime (machine P)
      (encodeGraph G) (some (encodeGraph (extend P G))) (T.eval (encodeGraph G).length)) := by
    obtain ⟨k, hk, he⟩ := execute P G
    refine ⟨⟨⟨k, he⟩, hk.trans ?_⟩⟩
    simp only [T, eval_add, eval_C, eval_mul]
    exact cost_mono (hW G)
  refine ⟨{
    tm := machine P
    inputAlphabet := Equiv.refl A
    outputAlphabet := Equiv.refl A
    time := T
    outputsFun := fun G => ?_ }⟩
  let Spec (i o : Word) := TM2OutputsInTime (machine P) i (some o) (T.eval (encodeGraph G).length)
  change Spec ((encodeGraph G).map id) ((encodeGraph (extend P G)).map id)
  rw [List.map_id, List.map_id]
  exact Classical.choice (out G)

end GraphPadding

open GraphPadding

theorem OMA.solution : OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1.H2 := by
  rintro a b (_ | d) hd j f ⟨hf⟩
  · exact (Nat.lt_irrefl 0 hd).elim
  let P : Params := ⟨a, b, d, j⟩
  obtain ⟨hg⟩ := poly P
  refine ⟨extend P ∘ f, TM2ComputableInPolyTime.comp .blank hf hg, ?_⟩
  intro φ m hm
  have h : P.extra (f φ).order = m := by
    change a * ((f φ).order + b) / (d+1) = m
    rw [← hm, Nat.mul_div_cancel _ hd]
  subst m
  exact pad_spec (f φ) (P.extra (f φ).order) j
