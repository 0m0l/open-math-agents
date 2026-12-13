import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R1

/-!
# Concrete Karp–Lipton Theorem (`ComplexityTheory.P_ne_NP.R6.H2.R1.H1`)

Self-contained machine-checked proof of the concrete Karp–Lipton theorem (1980) for the
pinned `FinTM2` complexity model (`ComplexityTheory.IsPolyTime`) and the pinned binary-gate
circuit model from `ComplexityTheory.P_ne_NP.R6`:

  If every language in `NP` is decided by polynomial-size binary-gate circuits
  (for all positive input lengths `n`), then `Π₂ᵖ ⊆ Σ₂ᵖ`.

Structure:
1. Multi-stack `FinTM2` subroutine embedding and polynomial-time composition.
2. Abstract Karp–Lipton level-2 collapse (`PiP C 2 ⊆ SigmaP C 2`) via witness-extension
   self-reduction and Circuit Value Problem (`CVP`).
3. Concrete `FinTM2` polynomial-time `PolyPredClass` instantiation.
4. Direct bridges from `R6` binary-gate circuits to `PHCircuit` (via a uniform 9-gate DNF
   gadget) and between triple-verifier `InPi2`/`InSigma2` and `PiP 2`/`SigmaP 2`,
   concluding `OMA.solution`.
-/

open Computability StateTransition Turing

namespace Turing

section Helpers

/-- Monotonicity of polynomial evaluation over `ℕ`. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Advancing a single deterministic step inside `EvalsToInTime`. -/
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
def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

/-- Iterating `flip bind f` on `none` always stays `none`. -/
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section OutputLengthBound

/-- Maximum number of `push` instructions executed along any branch of a `TM2.Stmt`. -/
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
def FinTM2.maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma FinTM2.stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tm.maxPushes := by
  unfold FinTM2.maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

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

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

/-- Explicit polynomial bounding the encoded output length of a `TM2ComputableInPolyTime`. -/
noncomputable def TM2ComputableInPolyTime.outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C h.tm.maxPushes

/-- Every polynomial-time `FinTM2` produces output of length at most `h.outputPoly.eval |eα a|`. -/
lemma TM2ComputableInPolyTime.output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ h.outputPoly.eval (eα a).length := by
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
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

/-- Combine host stacks `S_H` and callee stacks `S_M` on the sum stack index `K_H ⊕ M.K`. -/
def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

/-- Embed a statement of callee `M : FinTM2` into a host machine with stack index `K_H ⊕ M.K`,
label type `Λ_H ⊕ M.Λ`, and state type `σ_H × M.σ`, redirecting `M`'s `halt` to `Sum.inl (retLabel v_H)`. -/
def FinTM2.embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma FinTM2.stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f =>
      simp [embedStmt, TM2.stepAux]
  | halt =>
      simp [embedStmt, TM2.stepAux]

/-- **Universal Subroutine Frame Theorem:**
If callee `M` evaluates from `⟨some l, v_M, S_M⟩` to a halting configuration `⟨none, v_M', S_M'⟩`
in `steps` steps, then any host machine agreeing with `embedStmt retLabel (M.m ·)` on `Sum.inr`
evaluates from `⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩` to
`⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩` in the exact same number of steps,
leaving `S_H` and `v_H` completely unchanged. -/
lemma FinTM2.iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

/-- Bundled `EvalsToInTime` form of the Universal Subroutine Frame Theorem. -/
def FinTM2.evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

section Composition

/-- Stack index type for sequentially composing `M₁` and `M₂` with one reversal scratch stack. -/
inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

/-- Label type for sequentially composing `M₁` and `M₂`. -/
inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

/-- Named alphabet family for `CompStack M₁.K M₂.K`. -/
private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

/-- Embed `M₁` into the `left` side of `CompStack`/`CompLabel`. -/
private def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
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
private def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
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

private lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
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

private def fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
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

private def fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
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

/-- **Composition of Polynomial-Time Multi-Stack Turing Machines**
(discharging Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`):
if `f` is computable in polynomial time under `(eα, eβ)` and `g` is computable in polynomial time
under `(eβ, eγ)`, then `g ∘ f` is computable in polynomial time under `(eα, eγ)`. -/
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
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
  by_cases hβ : Nonempty βΓ
  · obtain ⟨b0⟩ := hβ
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
    let T : Polynomial ℕ :=
      h1.time + Polynomial.C 2 * h1.outputPoly + Polynomial.C 3 + h2.time.comp h1.outputPoly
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
        have hylen : y.length ≤ h1.outputPoly.eval n := h1.output_length_le_outputPoly a
        have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp h1.outputPoly).eval n := by
          rw [Polynomial.eval_comp]
          exact poly_eval_mono h2.time hylen
        have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
            h1.time.eval n))) ≤ T.eval n := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          omega
        exact evalsToInTime_mono hchain hbound }⟩
  · have hempty : ∀ b : β, eβ b = [] := fun b => by
      cases h : eβ b with
      | nil => rfl
      | cons x _ => exact absurd ⟨x⟩ hβ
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
          | .rev1 => .goto fun _ => .right M₂.main
          | .rev2 => .halt
          | .done => .halt }
    let T : Polynomial ℕ := h1.time + Polynomial.C (h2.time.eval 0 + 2)
    refine ⟨{
      tm := tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := T
      outputsFun := fun a => by
        have hy : eβ (f a) = [] := hempty (f a)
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
        have hnil1 : (haltList M₁ (List.map h1.outputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold haltList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hnil2 : (initList M₂ (List.map h2.inputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold initList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hp1_raw := h1.outputsFun a
        have hp1 : EvalsToInTime tm.step
            (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
            (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩)
            (h1.time.eval (eα a).length) := by
          rw [hinit_eq, ← hnil1]
          exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
            M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
        have hp2 : EvalsToInTime tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩) 1 :=
          evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hp3_raw := h2.outputsFun (f a)
        have hp3 : EvalsToInTime tm.step
            ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
            (h2.time.eval 0) := by
          rw [← hnil2]
          have hst : hp3_raw.steps ≤ h2.time.eval 0 := by simpa [hy] using hp3_raw.steps_le_m
          exact ⟨⟨hp3_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp3_raw.steps
            M₂.main M₂.initialState M₂.initialState _ _ hp3_raw.evals_in_steps⟩, hst⟩
        have hp4 : EvalsToInTime tm.step
            ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
            (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
          rw [hhalt_eq]
          exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
        have hbound : 1 + (h2.time.eval 0 + (1 + h1.time.eval (eα a).length)) ≤
            T.eval (eα a).length := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_C]; omega
        exact evalsToInTime_mono hchain hbound }⟩

end Composition

end Turing

namespace ComplexityTheory

open BitstringEncoding

/-- Polynomial-time computable functions (`IsPolyTime`) are closed under composition. -/
theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact Turing.TM2ComputableInPolyTime.comp m1 m2

/-- Boolean negation is computable in constant (hence polynomial) time. -/
theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool
      initialState := false
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b)
            (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1
        evals_in_steps := by
          cases b <;> rfl
        steps_le_m := by simp } }⟩


end ComplexityTheory

namespace ComplexityTheory.PolynomialHierarchy

/-- Prefix-free double-bit encoding of a bitstring: each bit `b` becomes `[true, b]`. -/
def encodeChunk (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

/-- Concrete injective linear-length pairing of two bitstrings:
`pairBits x y = encodeChunk x ++ [false, false] ++ y`. -/
def pairBits (x y : List Bool) : List Bool :=
  encodeChunk x ++ [false, false] ++ y

/-- Total left inverse of `pairBits`. -/
def unpairBits : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let p := unpairBits rest
      (b :: p.1, p.2)
  | false :: false :: rest => ([], rest)
  | rest => ([], rest)

theorem encodeChunk_length (l : List Bool) : (encodeChunk l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [encodeChunk] at ih ⊢
    omega

theorem pairBits_length (x y : List Bool) :
    (pairBits x y).length = 2 * x.length + 2 + y.length := by
  simp [pairBits, encodeChunk_length]
  omega

@[simp]
theorem unpairBits_pairBits (x y : List Bool) : unpairBits (pairBits x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change unpairBits (true :: b :: pairBits bs y) = (b :: bs, y)
    simp [unpairBits, ih]

theorem pairBits_injective {x₁ y₁ x₂ y₂ : List Bool}
    (h : pairBits x₁ y₁ = pairBits x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have := congrArg unpairBits h
  simpa using this

theorem unpairBits_fst_length_le (z : List Bool) : (unpairBits z).1.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_fst_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest => simp [unpairBits]
  | false :: true :: rest => simp [unpairBits]

theorem unpairBits_snd_length_le (z : List Bool) : (unpairBits z).2.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_snd_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest =>
      simp only [unpairBits, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairBits]

/-- Fixed-length padded encoding of a bitstring `z` of length `≤ B` into `2 * B` bits:
each bit `b` of `z` is encoded as `[true, b]`, padded with `2 * (B - z.length)` `false` bits. -/
def encodeZ (B : ℕ) (z : List Bool) : List Bool :=
  encodeChunk z ++ List.replicate (2 * (B - z.length)) false

/-- Total decoder for `encodeZ`: collects `b` from each `[true, b]` pair and skips
`[false, _]` padding pairs. -/
def decodeZ : List Bool → List Bool
  | true :: b :: rest => b :: decodeZ rest
  | false :: _ :: rest => decodeZ rest
  | _ => []

theorem encodeZ_length (B : ℕ) (z : List Bool) (hz : z.length ≤ B) :
    (encodeZ B z).length = 2 * B := by
  simp [encodeZ, encodeChunk_length]
  omega

private lemma decodeZ_replicate_false (k : ℕ) : decodeZ (List.replicate (2 * k) false) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, List.replicate_succ, List.replicate_succ]
    simpa [decodeZ] using ih

theorem decodeZ_encodeZ (B : ℕ) (z : List Bool) : decodeZ (encodeZ B z) = z := by
  induction z generalizing B with
  | nil =>
    simpa [encodeZ, encodeChunk] using decodeZ_replicate_false B
  | cons b bs ih =>
    change decodeZ (true :: b :: (encodeChunk bs ++ List.replicate (2 * (B - (bs.length + 1))) false)) =
      b :: bs
    have h : B - (bs.length + 1) = (B - 1) - bs.length := by omega
    rw [decodeZ, h]
    exact congrArg (b :: ·) (ih (B - 1))

theorem decodeZ_length_le (bs : List Bool) : (decodeZ bs).length ≤ bs.length := by
  match bs with
  | [] => simp [decodeZ]
  | [_] => simp [decodeZ]
  | true :: b :: rest =>
      have ih := decodeZ_length_le rest
      simp only [decodeZ, List.length_cons]
      omega
  | false :: _ :: rest =>
      have ih := decodeZ_length_le rest
      simp only [decodeZ, List.length_cons]
      omega

/-- Convert a list of booleans to a fixed-length vector, padding missing entries with `false`. -/
def listToVec (n : ℕ) (l : List Bool) : Fin n → Bool :=
  fun i => l.getD i.1 false

@[simp]
theorem listToVec_ofFn {n : ℕ} (v : Fin n → Bool) : listToVec n (List.ofFn v) = v := by
  funext i
  simp [listToVec, List.getD_eq_getElem?_getD]

theorem ofFn_listToVec {n : ℕ} (l : List Bool) (hl : l.length = n) :
    List.ofFn (listToVec n l) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi₁ hi₂
    simp [listToVec, List.getD_eq_getElem?_getD, hi₂]

/-! ### Concrete Straight-Line Boolean Circuits (`PHCircuit` & `PHMultiCircuit`) -/

/-- A fan-in-2 Boolean gate referencing wire indices strictly below `w`. -/
inductive PHGate (w : ℕ) where
  | const (b : Bool) : PHGate w
  | not (i : Fin w) : PHGate w
  | and (i j : Fin w) : PHGate w
  | or (i j : Fin w) : PHGate w
  deriving DecidableEq

/-- Evaluate a single gate given the Boolean values of all lower-indexed wires. -/
def evalGate {w : ℕ} (wire : Fin w → Bool) : PHGate w → Bool
  | .const b => b
  | .not i => !(wire i)
  | .and i j => wire i && wire j
  | .or i j => wire i || wire j

/-- Map wire indices of a gate along a function `f : Fin w₁ → Fin w₂`. -/
def PHGate.map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) : PHGate w₁ → PHGate w₂
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

@[simp]
theorem evalGate_map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) (wire : Fin w₂ → Bool) (g : PHGate w₁) :
    evalGate wire (g.map f) = evalGate (wire ∘ f) g := by
  cases g <;> rfl

/-- Evaluate the first `m` gates (`m ≤ s`) of a straight-line circuit on `n` input bits. -/
def evalWires {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) : (m : ℕ) → (hm : m ≤ s) → Fin (n + m) → Bool
  | 0, _, i => x i
  | m + 1, hm, i =>
      let prev := evalWires gates x m (Nat.le_of_succ_le hm)
      if hlt : i.1 < n + m then
        prev ⟨i.1, hlt⟩
      else
        evalGate prev (gates ⟨m, hm⟩)

/-- Stability of wire evaluation under adding more gates. -/
theorem evalWires_lt {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ s) (i : Fin (n + m₁)) :
    evalWires gates x m₂ hm₂ ⟨i.1, by omega⟩ =
      evalWires gates x m₁ (le_trans h₁₂ hm₂) i := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst h0
    rfl
  | succ m₂ ih =>
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : i.1 < n + m₂ := by omega
      simp only [evalWires, dif_pos hlt]
      exact ih hle (Nat.le_of_succ_le hm₂)

/-- Wire evaluation at an input wire `< n` returns the input bit. -/
theorem evalWires_input {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m : ℕ} (hm : m ≤ s) (i : Fin n) :
    evalWires gates x m hm ⟨i.1, by omega⟩ = x i := by
  simpa [evalWires] using evalWires_lt gates x (Nat.zero_le m) hm i

/-- Wire evaluation at gate wire `n + k` equals `evalGate` on the previous `n + k` wires. -/
theorem evalWires_gate {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m : ℕ} (hm : m ≤ s) (k : Fin m) :
    evalWires gates x m hm ⟨n + k.1, by omega⟩ =
      evalGate (evalWires gates x k.1 (by omega)) (gates ⟨k.1, by omega⟩) := by
  have hle : k.1 + 1 ≤ m := k.2
  have hStep := evalWires_lt gates x hle hm ⟨n + k.1, by omega⟩
  rw [hStep]
  simp [evalWires]

/-- Wire evaluation depends only on the gates at indices `< m`. -/
theorem evalWires_congr {n s₁ s₂ : ℕ}
    (gates₁ : (k : Fin s₁) → PHGate (n + k.1))
    (gates₂ : (k : Fin s₂) → PHGate (n + k.1))
    (x : Fin n → Bool) (m : ℕ) (hm₁ : m ≤ s₁) (hm₂ : m ≤ s₂)
    (hEq : ∀ k : ℕ, (hk : k < m) → gates₁ ⟨k, by omega⟩ = gates₂ ⟨k, by omega⟩) :
    evalWires gates₁ x m hm₁ = evalWires gates₂ x m hm₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [evalWires]
    have hPrev := ih (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂)
      (fun k hk => hEq k (Nat.lt_succ_of_lt hk))
    split_ifs with hlt
    · exact congrFun hPrev ⟨i.1, hlt⟩
    · rw [hPrev, hEq m (Nat.lt_succ_self m)]

/-- A single-output straight-line Boolean circuit with `n` input bits and `s` gates. -/
structure PHCircuit (n s : ℕ) where
  gates : (k : Fin s) → PHGate (n + k.1)
  out : Fin (n + s)

/-- Evaluate a single-output Boolean circuit on an `n`-bit input. -/
def PHCircuit.eval {n s : ℕ} (c : PHCircuit n s) (x : Fin n → Bool) : Bool :=
  evalWires c.gates x s le_rfl c.out

/-- A multi-output straight-line Boolean circuit with `n` inputs, `s` gates, and `m` outputs. -/
structure PHMultiCircuit (n s m : ℕ) where
  gates : (k : Fin s) → PHGate (n + k.1)
  outs : Fin m → Fin (n + s)

/-- Evaluate a multi-output Boolean circuit on an `n`-bit input. -/
def PHMultiCircuit.evalMulti {n s m : ℕ} (c : PHMultiCircuit n s m) (x : Fin n → Bool) :
    Fin m → Bool :=
  fun j => evalWires c.gates x s le_rfl (c.outs j)

/-- A language `L : List Bool → Bool` has polynomial-size circuits (`L ∈ P/poly`). -/
def HasPolyCircuits (L : List Bool → Bool) : Prop :=
  ∃ sPoly : Polynomial ℕ, ∀ n : ℕ, ∃ c : PHCircuit n (sPoly.eval n),
    ∀ x : Fin n → Bool, c.eval x = L (List.ofFn x)

/-- Fixed-width unary wire encoding of `i : Fin w` into `W` bits (`w ≤ W`). -/
def encodeWire {w W : ℕ} (i : Fin w) : List Bool :=
  List.ofFn fun k : Fin W => decide (k.1 < i.1)

/-- Total decoder for `encodeWire` when `0 < w`. -/
def decodeWire {w : ℕ} (hw : 0 < w) (l : List Bool) : Fin w :=
  ⟨min (l.count true) (w - 1), by omega⟩

theorem encodeWire_length {w W : ℕ} (i : Fin w) : (encodeWire (W := W) i).length = W := by
  simp [encodeWire]

private lemma count_true_ofFn_lt {W : ℕ} (a : ℕ) (ha : a ≤ W) :
    (List.ofFn fun k : Fin W => decide (k.1 < a)).count true = a := by
  induction W generalizing a with
  | zero =>
    have h0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst h0
    simp
  | succ W ih =>
    rw [List.ofFn_succ, List.count_cons]
    cases a with
    | zero =>
      have ih0 := ih 0 (Nat.zero_le W)
      simp only [Nat.not_lt_zero, decide_false] at ih0 ⊢
      simpa using ih0
    | succ a =>
      have h0 : decide ((0 : Fin (W + 1)).1 < a + 1) = true := by simp
      have hSucc : (fun k : Fin W => decide (k.succ.1 < a + 1)) =
          (fun k : Fin W => decide (k.1 < a)) := by
        funext k; simp [Fin.val_succ]
      rw [h0, hSucc, ih a (Nat.le_of_succ_le_succ ha)]
      simp

theorem decodeWire_encodeWire {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) (i : Fin w) :
    decodeWire hw (encodeWire (W := W) i) = i := by
  apply Fin.ext
  dsimp only [decodeWire, encodeWire]
  rw [count_true_ofFn_lt i.1 (by omega)]
  omega

/-- Bit-width of a single encoded gate in a circuit with total wire count `W = n + s`. -/
def gateEncLen (W : ℕ) : ℕ := 3 + 2 * W

/-- Total bitstring encoding length of a `PHCircuit n s`. -/
def circuitEncLen (n s : ℕ) : ℕ := s * gateEncLen (n + s) + (n + s)

/-- Encode a single gate `g : PHGate w` (`w ≤ W`) into `3 + 2 * W` bits. -/
def encodeGate {w W : ℕ} : PHGate w → List Bool
  | .const false => [false, false, false] ++ List.replicate (2 * W) false
  | .const true  => [false, false, true]  ++ List.replicate (2 * W) false
  | .not i       => [false, true, false]  ++ encodeWire (W := W) i ++ List.replicate W false
  | .and i j     => [true, false, false]  ++ encodeWire (W := W) i ++ encodeWire (W := W) j
  | .or i j      => [true, true, false]   ++ encodeWire (W := W) i ++ encodeWire (W := W) j

/-- Decode a gate `PHGate w` from a bitstring block of width `3 + 2 * W` (total for `0 < w`). -/
def decodeGate {w : ℕ} (W : ℕ) (hw : 0 < w) (bs : List Bool) : PHGate w :=
  let b0 := bs.getD 0 false
  let b1 := bs.getD 1 false
  let b2 := bs.getD 2 false
  let w1 := decodeWire hw ((bs.drop 3).take W)
  let w2 := decodeWire hw ((bs.drop (3 + W)).take W)
  if !b0 && !b1 && !b2 then .const false
  else if !b0 && !b1 && b2 then .const true
  else if !b0 && b1 && !b2 then .not w1
  else if b0 && !b1 && !b2 then .and w1 w2
  else .or w1 w2

theorem encodeGate_length {w W : ℕ} (g : PHGate w) :
    (encodeGate (W := W) g).length = gateEncLen W := by
  cases g with
  | const b => cases b <;> simp [encodeGate, gateEncLen] <;> omega
  | not i => simp [encodeGate, gateEncLen, encodeWire_length]; omega
  | and i j => simp [encodeGate, gateEncLen, encodeWire_length]; omega
  | or i j => simp [encodeGate, gateEncLen, encodeWire_length]; omega

theorem decodeGate_encodeGate {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) (g : PHGate w) :
    decodeGate W hw (encodeGate (W := W) g) = g := by
  cases g with
  | const b =>
    cases b <;> simp [encodeGate, decodeGate, List.getD_eq_getElem?_getD]
  | not i =>
    have hTake : ((encodeWire (W := W) i ++ List.replicate W false).take W) =
        encodeWire (W := W) i := by
      rw [List.take_left' (encodeWire_length i)]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake]
    exact congrArg PHGate.not (decodeWire_encodeWire hw hW i)
  | and i j =>
    have hTake1 : ((encodeWire (W := W) i ++ encodeWire (W := W) j).take W) =
        encodeWire (W := W) i :=
      List.take_left' (encodeWire_length i)
    have hDrop2 : (true :: false :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W) = encodeWire (W := W) j := by
      rw [Nat.add_comm 3 W, ← List.drop_drop]
      simp [encodeWire_length]
    have hTake2 : ((true :: false :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W)).take W = encodeWire (W := W) j := by
      rw [hDrop2, List.take_of_length_le (by simp [encodeWire_length])]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake1, hTake2]
    rw [decodeWire_encodeWire hw hW i, decodeWire_encodeWire hw hW j]
  | or i j =>
    have hTake1 : ((encodeWire (W := W) i ++ encodeWire (W := W) j).take W) =
        encodeWire (W := W) i :=
      List.take_left' (encodeWire_length i)
    have hDrop2 : (true :: true :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W) = encodeWire (W := W) j := by
      rw [Nat.add_comm 3 W, ← List.drop_drop]
      simp [encodeWire_length]
    have hTake2 : ((true :: true :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W)).take W = encodeWire (W := W) j := by
      rw [hDrop2, List.take_of_length_le (by simp [encodeWire_length])]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake1, hTake2]
    rw [decodeWire_encodeWire hw hW i, decodeWire_encodeWire hw hW j]

/-- Encode a circuit `c : PHCircuit n s` (`0 < n`) into a bitstring of length `circuitEncLen n s`. -/
def encodeCircuit {n s : ℕ} (c : PHCircuit n s) : List Bool :=
  (List.ofFn fun k : Fin s => encodeGate (W := n + s) (c.gates k)).flatten ++
    encodeWire (W := n + s) c.out

/-- Decode any bitstring into a `PHCircuit n s` (total for `0 < n`). -/
def decodeCircuit {n s : ℕ} (hn : 0 < n) (bs : List Bool) : PHCircuit n s where
  gates k :=
    let W := n + s
    let G := gateEncLen W
    decodeGate W (by omega) ((bs.drop (k.1 * G)).take G)
  out :=
    let W := n + s
    let G := gateEncLen W
    decodeWire (by omega) ((bs.drop (s * G)).take W)

private lemma length_flatten_ofFn_const {α : Type*} {s L : ℕ} (f : Fin s → List α)
    (hf : ∀ k, (f k).length = L) : (List.ofFn f).flatten.length = s * L := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
      ih (fun k => f k.succ) (fun k => hf k.succ)]
    ring

private lemma drop_take_flatten_ofFn {α : Type*} {s L : ℕ} (f : Fin s → List α)
    (hf : ∀ k, (f k).length = L) (tail : List α) (k : Fin s) :
    (((List.ofFn f).flatten ++ tail).drop (k.1 * L)).take L = f k := by
  induction s with
  | zero => exact Fin.elim0 k
  | succ s ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    refine Fin.cases ?_ ?_ k
    · simp [hf 0]
    · intro k'
      have hMul : (k'.succ.1) * L = L + k'.1 * L := by
        simp [Fin.val_succ]; ring
      have hDrop0 : (f 0 ++ ((List.ofFn fun i : Fin s => f i.succ).flatten ++ tail)).drop L =
          (List.ofFn fun i : Fin s => f i.succ).flatten ++ tail := by
        rw [← hf 0, List.drop_left]
      rw [hMul, ← List.drop_drop, hDrop0]
      exact ih (fun j => f j.succ) (fun j => hf j.succ) k'

theorem encodeCircuit_length {n s : ℕ} (c : PHCircuit n s) :
    (encodeCircuit c).length = circuitEncLen n s := by
  simp only [encodeCircuit, circuitEncLen, List.length_append, encodeWire_length]
  rw [length_flatten_ofFn_const _ (fun k => encodeGate_length (W := n + s) (c.gates k))]

theorem decodeCircuit_encodeCircuit {n s : ℕ} (hn : 0 < n) (c : PHCircuit n s) :
    decodeCircuit hn (encodeCircuit c) = c := by
  cases c with
  | mk gates out =>
    dsimp only [decodeCircuit, encodeCircuit]
    congr 1
    · funext k
      have hSlice := drop_take_flatten_ofFn
        (f := fun j : Fin s => encodeGate (W := n + s) (gates j))
        (hf := fun j => encodeGate_length (W := n + s) (gates j))
        (tail := encodeWire (W := n + s) out)
        k
      rw [hSlice]
      exact decodeGate_encodeGate (w := n + k.1) (W := n + s) (by omega) (by omega) (gates k)
    · have hFlatLen :
          (List.ofFn fun j : Fin s =>
            encodeGate (W := n + s) (gates j)).flatten.length =
          s * gateEncLen (n + s) :=
        length_flatten_ofFn_const _ (fun j => encodeGate_length (W := n + s) (gates j))
      have hDrop :
          ((List.ofFn fun j : Fin s =>
            encodeGate (W := n + s) (gates j)).flatten ++
            encodeWire (W := n + s) out).drop (s * gateEncLen (n + s)) =
          encodeWire (W := n + s) out := by
        rw [← hFlatLen, List.drop_left]
      rw [hDrop, List.take_of_length_le (by simp [encodeWire_length])]
      exact decodeWire_encodeWire (w := n + s) (W := n + s) (by omega) le_rfl out

/-!
## Section 3: Polynomial-Time Predicate Abstraction and the Polynomial Hierarchy
-/

/-- Every polynomial with `ℕ` coefficients is monotone on `ℕ`. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Complement of a bitstring language `L : List Bool → Bool`. -/
def complLang (L : List Bool → Bool) : List Bool → Bool :=
  fun x => !(L x)

@[simp]
theorem complLang_apply (L : List Bool → Bool) (x : List Bool) : complLang L x = !(L x) := rfl

@[simp]
theorem complLang_complLang (L : List Bool → Bool) : complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-- Adaptive polynomial-time bit-accumulation loop: starting from `[]`, perform `steps` iterations,
each time appending the single bit `stepBit (pairBits u acc)` to `acc`. -/
def bitLoop (stepBit : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, u =>
      let acc := bitLoop stepBit k u
      acc ++ [stepBit (pairBits u acc)]

theorem bitLoop_length (stepBit : List Bool → Bool) (steps : ℕ) (u : List Bool) :
    (bitLoop stepBit steps u).length = steps := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    simp [bitLoop, ih]

/-- Witness-length upper bound polynomial `q(n) = p₂(2 * n + 2 + p₁(n))` for Karp–Lipton. -/
noncomputable def klWitnessBoundPoly (p₁ p₂ : Polynomial ℕ) : Polynomial ℕ :=
  p₂.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁)

/-- Fixed query bitstring length `M(n) = 4 * n + 6 + 4 * p₁(n) + 4 * q(n)` for Karp–Lipton. -/
noncomputable def klQueryLenPoly (p₁ p₂ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 6 +
    Polynomial.C 4 * p₁ + Polynomial.C 4 * klWitnessBoundPoly p₁ p₂

theorem klQueryLenPoly_pos (p₁ p₂ : Polynomial ℕ) (n : ℕ) :
    0 < (klQueryLenPoly p₁ p₂).eval n := by
  simp [klQueryLenPoly]

/-- Construct the fixed-length padded prefix query for Karp–Lipton self-reduction from
`u = pairBits (pairBits (pairBits x encD) y) acc`. -/
noncomputable def klPrefixQuery (p₁ p₂ : Polynomial ℕ) (u : List Bool) : List Bool :=
  let u2 := (unpairBits u).1
  let acc := (unpairBits u).2
  let u1 := (unpairBits u2).1
  let y := (unpairBits u2).2
  let x := (unpairBits u1).1
  let q := (klWitnessBoundPoly p₁ p₂).eval x.length
  pairBits (pairBits x (encodeZ (p₁.eval x.length) y)) (encodeZ (2 * q) (acc ++ [true]))

theorem klPrefixQuery_length_exact (p₁ p₂ : Polynomial ℕ) (x encD y acc : List Bool)
    (hy : y.length ≤ p₁.eval x.length)
    (hacc : acc.length + 1 ≤ 2 * (klWitnessBoundPoly p₁ p₂).eval x.length) :
    (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x encD) y) acc)).length =
      (klQueryLenPoly p₁ p₂).eval x.length := by
  simp only [klPrefixQuery, unpairBits_pairBits, pairBits_length]
  rw [encodeZ_length _ y hy, encodeZ_length _ (acc ++ [true]) (by simp; omega)]
  simp only [klQueryLenPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

theorem klPrefixQuery_length_poly_bound (p₁ p₂ : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ u : List Bool, (klPrefixQuery p₁ p₂ u).length ≤ Q.eval u.length := by
  refine ⟨Polynomial.C 10 * Polynomial.X + Polynomial.C 8 +
      Polynomial.C 4 * p₁ + Polynomial.C 4 * klWitnessBoundPoly p₁ p₂, fun u => ?_⟩
  dsimp only [klPrefixQuery]
  have hx : (unpairBits (unpairBits (unpairBits u).1).1).1.length ≤ u.length :=
    le_trans (unpairBits_fst_length_le _)
      (le_trans (unpairBits_fst_length_le _) (unpairBits_fst_length_le _))
  have hy : (unpairBits (unpairBits u).1).2.length ≤ u.length :=
    le_trans (unpairBits_snd_length_le _) (unpairBits_fst_length_le _)
  have hacc : (unpairBits u).2.length ≤ u.length := unpairBits_snd_length_le _
  have hp1 := poly_eval_mono p₁ hx
  have hq := poly_eval_mono (klWitnessBoundPoly p₁ p₂) hx
  simp only [pairBits_length, encodeZ, List.length_append, encodeChunk_length,
    List.length_replicate, List.length_cons, List.length_nil,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Circuit Value Problem (`CVP`): given `u = pairBits (pairBits encD inp) tag`, decode
`encD` as a `PHCircuit (mPoly(|tag|)) (sPoly(|tag|))` and evaluate it on `inp`. -/
def cvpEval (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n) (u : List Bool) : Bool :=
  let u1 := (unpairBits u).1
  let tag := (unpairBits u).2
  let encD := (unpairBits u1).1
  let inp := (unpairBits u1).2
  let n := tag.length
  (decodeCircuit (s := sPoly.eval n) (hm n) encD).eval (listToVec (mPoly.eval n) inp)

/-- A clean, minimal abstraction of polynomial-time decidable languages (`P`) and polynomial-time
computable functions (`FP`).

Every field corresponds to a standard textbook closure property of `P`/`FP`:
- Boolean closure (`const_mem`, `not_mem`, `and_mem`) and composition (`comp_lang`, `id_fun`,
  `comp_fun`),
- Pairing/unpairing, appending, constant lists, and polynomial length comparisons,
- Polynomial-bounded threshold counting (`bounded_threshold_mem`),
- Polynomial-bounded adaptive bit loops (`bitLoop_fun`),
- Concrete polynomial-time bitstring operations (`lautemannXorSlice`, `decodeZ`, `klPrefixQuery`)
  and the Circuit Value Problem (`cvp_mem`, Ladner 1975).

This abstraction is designed to instantiate directly to
`LeanComplexity.Complexity.IsPolyTime` once Turing-machine subroutine
composition is available, while `PolyPredClass.allPolyBounded` below witnesses consistency. -/
structure PolyPredClass where
  langs : Set (List Bool → Bool)
  funs : Set (List Bool → List Bool)
  fun_poly_bound : ∀ {f}, f ∈ funs → ∃ q : Polynomial ℕ, ∀ x, (f x).length ≤ q.eval x.length
  const_mem : ∀ b : Bool, (fun _ => b) ∈ langs
  not_mem : ∀ {L}, L ∈ langs → complLang L ∈ langs
  and_mem : ∀ {L₁ L₂}, L₁ ∈ langs → L₂ ∈ langs → (fun x => L₁ x && L₂ x) ∈ langs
  comp_lang : ∀ {L f}, L ∈ langs → f ∈ funs → (L ∘ f) ∈ langs
  id_fun : id ∈ funs
  const_fun : ∀ c : List Bool, (fun _ => c) ∈ funs
  comp_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (f ∘ g) ∈ funs
  fst_unpair_fun : (fun z => (unpairBits z).1) ∈ funs
  snd_unpair_fun : (fun z => (unpairBits z).2) ∈ funs
  pair_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (fun z => pairBits (f z) (g z)) ∈ funs
  append_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (fun z => f z ++ g z) ∈ funs
  len_le_poly_mem : ∀ {f g} (p : Polynomial ℕ), f ∈ funs → g ∈ funs →
    (fun z => decide ((f z).length ≤ p.eval (g z).length)) ∈ langs
  bitLoop_fun :
    ∀ {stepBit : List Bool → Bool} {g : List Bool → List Bool} (q : Polynomial ℕ),
      stepBit ∈ langs → g ∈ funs →
      (fun u => bitLoop stepBit (q.eval (g u).length) u) ∈ funs
  decodeZ_fun : decodeZ ∈ funs
  klPrefixQuery_fun : ∀ p₁ p₂ : Polynomial ℕ, klPrefixQuery p₁ p₂ ∈ funs
  cvp_mem : ∀ (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n),
    cvpEval mPoly sPoly hm ∈ langs


/-- Derived closure of `C.langs` under disjunction `||`. -/
theorem PolyPredClass.or_mem (C : PolyPredClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ C.langs) : (fun x => L₁ x || L₂ x) ∈ C.langs := by
  have h : (fun x => L₁ x || L₂ x) = complLang (fun x => complLang L₁ x && complLang L₂ x) := by
    funext x
    simp only [complLang]
    cases L₁ x <;> cases L₂ x <;> rfl
  rw [h]
  exact C.not_mem (C.and_mem (C.not_mem h₁) (C.not_mem h₂))

/-- Derived closure of `C.langs` under exact length equality `(f z).length = p(|g z|)`. -/
theorem PolyPredClass.len_eq_poly_mem (C : PolyPredClass) {f g : List Bool → List Bool}
    (p : Polynomial ℕ) (hf : f ∈ C.funs) (hg : g ∈ C.funs) :
    (fun z => decide ((f z).length = p.eval (g z).length)) ∈ C.langs := by
  have hLe : (fun z => decide ((f z).length ≤ p.eval (g z).length)) ∈ C.langs :=
    C.len_le_poly_mem p hf hg
  have hCons : (fun z => [false] ++ f z) ∈ C.funs := C.append_fun (C.const_fun [false]) hf
  have hGe : complLang (fun z => decide (([false] ++ f z).length ≤ p.eval (g z).length)) ∈
      C.langs := C.not_mem (C.len_le_poly_mem p hCons hg)
  have hEq : (fun z => decide ((f z).length = p.eval (g z).length)) =
      (fun z => decide ((f z).length ≤ p.eval (g z).length) &&
        complLang (fun z => decide (([false] ++ f z).length ≤ p.eval (g z).length)) z) := by
    funext z
    simp only [complLang_apply, List.length_append, List.length_singleton]
    by_cases h1 : (f z).length = p.eval (g z).length
    · simp [h1]
    · by_cases h2 : (f z).length ≤ p.eval (g z).length
      · have h3 : 1 + (f z).length ≤ p.eval (g z).length := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  rw [hEq]
  exact C.and_mem hLe hGe

/-- Levels of the Polynomial Hierarchy relative to `C`:
`PHLevel C true k` is `Σ_k^p`, and `PHLevel C false k` is `Π_k^p`. -/
def PHLevel (C : PolyPredClass) : Bool → ℕ → Set (List Bool → Bool)
  | _, 0 => C.langs
  | true, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C false k,
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (pairBits x w) = true }
  | false, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C true k,
          ∀ x : List Bool, L x = true ↔
            ∀ w : List Bool, w.length ≤ p.eval x.length → R (pairBits x w) = true }

/-- The `k`-th existential level `Σ_k^p` of the Polynomial Hierarchy over `C`. -/
abbrev SigmaP (C : PolyPredClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C true k

/-- The `k`-th universal level `Π_k^p` of the Polynomial Hierarchy over `C`. -/
abbrev PiP (C : PolyPredClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C false k

/-- The Polynomial Hierarchy `PH = ⋃ k, Σ_k^p` over `C`. -/
def PH (C : PolyPredClass) : Set (List Bool → Bool) := ⋃ k : ℕ, SigmaP C k

theorem sigmaP_zero (C : PolyPredClass) : SigmaP C 0 = C.langs := rfl

theorem piP_zero (C : PolyPredClass) : PiP C 0 = C.langs := rfl

/-- Fixed-length prefix-extension language used in the Karp–Lipton self-reduction. -/
private noncomputable def klPrefExtLang (p₁ p₂ : Polynomial ℕ) (V : List Bool → Bool)
    (u : List Bool) : Bool :=
  let u1 := (unpairBits u).1
  let x := (unpairBits u1).1
  let y := decodeZ (unpairBits u1).2
  let pref := decodeZ (unpairBits u).2
  let B := 2 * (klWitnessBoundPoly p₁ p₂).eval x.length
  decide (pref.length ≤ B ∧
    ∃ sufVec : Fin (B - pref.length) → Bool,
      let bs := pref ++ List.ofFn sufVec
      (decodeZ bs).length ≤ p₂.eval (pairBits x y).length ∧
      V (pairBits (pairBits x y) (decodeZ bs)) = true)

private lemma klPrefExtLang_mem_sigmaP1 (C : PolyPredClass) (p₁ p₂ : Polynomial ℕ)
    {V : List Bool → Bool} (hV : V ∈ C.langs) :
    klPrefExtLang p₁ p₂ V ∈ SigmaP C 1 := by
  let q := klWitnessBoundPoly p₁ p₂
  let twoQ := Polynomial.C 2 * q
  let gU : List Bool → List Bool := fun w => (unpairBits w).1
  let gSuf : List Bool → List Bool := fun w => (unpairBits w).2
  let gU1 : List Bool → List Bool := fun w => (unpairBits (gU w)).1
  let gX : List Bool → List Bool := fun w => (unpairBits (gU1 w)).1
  let gY : List Bool → List Bool := fun w => decodeZ (unpairBits (gU1 w)).2
  let gPref : List Bool → List Bool := fun w => decodeZ (unpairBits (gU w)).2
  let gBS : List Bool → List Bool := fun w => gPref w ++ gSuf w
  let gZ : List Bool → List Bool := fun w => decodeZ (gBS w)
  let gXY : List Bool → List Bool := fun w => pairBits (gX w) (gY w)
  have hgU : gU ∈ C.funs := C.fst_unpair_fun
  have hgSuf : gSuf ∈ C.funs := C.snd_unpair_fun
  have hgU1 : gU1 ∈ C.funs := C.comp_fun C.fst_unpair_fun hgU
  have hgX : gX ∈ C.funs := C.comp_fun C.fst_unpair_fun hgU1
  have hgY : gY ∈ C.funs := C.comp_fun C.decodeZ_fun (C.comp_fun C.snd_unpair_fun hgU1)
  have hgPref : gPref ∈ C.funs := C.comp_fun C.decodeZ_fun (C.comp_fun C.snd_unpair_fun hgU)
  have hgBS : gBS ∈ C.funs := C.append_fun hgPref hgSuf
  have hgZ : gZ ∈ C.funs := C.comp_fun C.decodeZ_fun hgBS
  have hgXY : gXY ∈ C.funs := C.pair_fun hgX hgY
  have hCheckLen : (fun w => decide ((gBS w).length = twoQ.eval (gX w).length)) ∈ C.langs :=
    C.len_eq_poly_mem twoQ hgBS hgX
  have hCheckZLen : (fun w => decide ((gZ w).length ≤ p₂.eval (gXY w).length)) ∈ C.langs :=
    C.len_le_poly_mem p₂ hgZ hgXY
  have hCheckV : (fun w => V (pairBits (gXY w) (gZ w))) ∈ C.langs :=
    C.comp_lang hV (C.pair_fun hgXY hgZ)
  let inner : List Bool → Bool := fun w =>
    decide ((gBS w).length = twoQ.eval (gX w).length) &&
    (decide ((gZ w).length ≤ p₂.eval (gXY w).length) && V (pairBits (gXY w) (gZ w)))
  have hInner : inner ∈ C.langs := C.and_mem hCheckLen (C.and_mem hCheckZLen hCheckV)
  refine ⟨twoQ, inner, hInner, fun u => ?_⟩
  simp only [klPrefExtLang, inner, gU, gSuf, gU1, gX, gY, gPref, gBS, gZ, gXY, twoQ, q,
    unpairBits_pairBits, decide_eq_true_eq, Bool.and_eq_true, List.length_append,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hxLeU : (unpairBits (unpairBits u).1).1.length ≤ u.length :=
    le_trans (unpairBits_fst_length_le _) (unpairBits_fst_length_le _)
  have hqMono : (klWitnessBoundPoly p₁ p₂).eval (unpairBits (unpairBits u).1).1.length ≤
      (klWitnessBoundPoly p₁ p₂).eval u.length :=
    poly_eval_mono (klWitnessBoundPoly p₁ p₂) hxLeU
  constructor
  · rintro ⟨hPrefLe, sufVec, hZLen, hVTrue⟩
    refine ⟨List.ofFn sufVec, ?_, ?_, hZLen, hVTrue⟩
    · simp only [List.length_ofFn]; omega
    · simp only [List.length_ofFn]; omega
  · rintro ⟨suf, _, hLenEq, hZLen, hVTrue⟩
    refine ⟨by omega, listToVec _ suf, ?_⟩
    have hOfFn : List.ofFn (listToVec
        (2 * (klWitnessBoundPoly p₁ p₂).eval (unpairBits (unpairBits u).1).1.length -
          (decodeZ (unpairBits u).2).length) suf) = suf :=
      ofFn_listToVec suf (by omega)
    rw [hOfFn]
    exact ⟨hZLen, hVTrue⟩

/-- Bit-step predicate for the Karp–Lipton self-reduction loop. -/
private noncomputable def klStepBit (p₁ p₂ sPoly : Polynomial ℕ) (w : List Bool) : Bool :=
  let u2 := (unpairBits w).1
  let u1 := (unpairBits u2).1
  let x := (unpairBits u1).1
  let encD := (unpairBits u1).2
  cvpEval (klQueryLenPoly p₁ p₂) (sPoly.comp (klQueryLenPoly p₁ p₂))
    (klQueryLenPoly_pos p₁ p₂)
    (pairBits (pairBits encD (klPrefixQuery p₁ p₂ w)) x)

private lemma cvpEval_pairBits (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n)
    (encD inp tag : List Bool) :
    cvpEval mPoly sPoly hm (pairBits (pairBits encD inp) tag) =
      (decodeCircuit (s := sPoly.eval tag.length) (hm tag.length) encD).eval
        (listToVec (mPoly.eval tag.length) inp) := by
  dsimp only [cvpEval]
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]

private lemma klStepBit_encodeCircuit (p₁ p₂ sPoly : Polynomial ℕ)
    (x y acc : List Bool)
    (D : PHCircuit ((klQueryLenPoly p₁ p₂).eval x.length)
      ((sPoly.comp (klQueryLenPoly p₁ p₂)).eval x.length)) :
    klStepBit p₁ p₂ sPoly (pairBits (pairBits (pairBits x (encodeCircuit D)) y) acc) =
      D.eval (listToVec ((klQueryLenPoly p₁ p₂).eval x.length)
        (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x (encodeCircuit D)) y) acc))) := by
  dsimp only [klStepBit]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [cvpEval_pairBits, decodeCircuit_encodeCircuit (klQueryLenPoly_pos p₁ p₂ x.length) D]

private lemma klPrefExtLang_klPrefixQuery (p₁ p₂ : Polynomial ℕ) (V : List Bool → Bool)
    (x encD y acc : List Bool)
    (hLen : acc.length + 1 ≤ 2 * (klWitnessBoundPoly p₁ p₂).eval x.length) :
    klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x encD) y) acc)) = true ↔
      ∃ suf' : List Bool, suf'.length = 2 * (klWitnessBoundPoly p₁ p₂).eval x.length - (acc.length + 1) ∧
        (decodeZ ((acc ++ [true]) ++ suf')).length ≤ p₂.eval (pairBits x y).length ∧
        V (pairBits (pairBits x y) (decodeZ ((acc ++ [true]) ++ suf'))) = true := by
  dsimp only [klPrefExtLang, klPrefixQuery]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [decodeZ_encodeZ, decodeZ_encodeZ, decide_eq_true_eq]
  have hAcc1 : (acc ++ [true]).length = acc.length + 1 := by simp
  constructor
  · rintro ⟨_, sufVec, h1, h2⟩
    exact ⟨List.ofFn sufVec, by simp [hAcc1], h1, h2⟩
  · rintro ⟨suf', hSuf'Len, h1, h2⟩
    refine ⟨by omega, listToVec _ suf', ?_⟩
    have hOfFn : List.ofFn (listToVec
        (2 * (klWitnessBoundPoly p₁ p₂).eval x.length - (acc ++ [true]).length) suf') = suf' :=
      ofFn_listToVec suf' (by omega)
    rw [hOfFn]
    exact ⟨h1, h2⟩

/-- Witness-extraction loop for Karp–Lipton self-reduction. -/
private noncomputable def klWitnessZ (p₁ p₂ sPoly : Polynomial ℕ) (u : List Bool) : List Bool :=
  let x := (unpairBits (unpairBits u).1).1
  decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) ((Polynomial.C 2 * klWitnessBoundPoly p₁ p₂).eval x.length) u)

/-- Inner validity check for the Karp–Lipton `Σ₂` verifier. -/
private noncomputable def klCheckValid (p₁ p₂ sPoly : Polynomial ℕ) (V : List Bool → Bool)
    (u : List Bool) : Bool :=
  let x := (unpairBits (unpairBits u).1).1
  let y := (unpairBits u).2
  let xy := pairBits x y
  let z := klWitnessZ p₁ p₂ sPoly u
  decide (z.length ≤ p₂.eval xy.length) && V (pairBits xy z)

private lemma klCheckValid_mem_langs (C : PolyPredClass) (p₁ p₂ sPoly : Polynomial ℕ)
    {V : List Bool → Bool} (hV : V ∈ C.langs) :
    klCheckValid p₁ p₂ sPoly V ∈ C.langs := by
  let M := klQueryLenPoly p₁ p₂
  let sComp := sPoly.comp M
  let wU2 : List Bool → List Bool := fun w => (unpairBits w).1
  let wU1 : List Bool → List Bool := fun w => (unpairBits (wU2 w)).1
  let wX : List Bool → List Bool := fun w => (unpairBits (wU1 w)).1
  let wEncD : List Bool → List Bool := fun w => (unpairBits (wU1 w)).2
  have hwU2 : wU2 ∈ C.funs := C.fst_unpair_fun
  have hwU1 : wU1 ∈ C.funs := C.comp_fun C.fst_unpair_fun hwU2
  have hwX : wX ∈ C.funs := C.comp_fun C.fst_unpair_fun hwU1
  have hwEncD : wEncD ∈ C.funs := C.comp_fun C.snd_unpair_fun hwU1
  have hCvpIn : (fun w => pairBits (pairBits (wEncD w) (klPrefixQuery p₁ p₂ w)) (wX w)) ∈ C.funs :=
    C.pair_fun (C.pair_fun hwEncD (C.klPrefixQuery_fun p₁ p₂)) hwX
  have hStepBit : klStepBit p₁ p₂ sPoly ∈ C.langs :=
    C.comp_lang (C.cvp_mem M sComp (klQueryLenPoly_pos p₁ p₂)) hCvpIn
  let uX : List Bool → List Bool := fun u => (unpairBits (unpairBits u).1).1
  let uY : List Bool → List Bool := fun u => (unpairBits u).2
  have huX : uX ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have huY : uY ∈ C.funs := C.snd_unpair_fun
  let twoQ := Polynomial.C 2 * klWitnessBoundPoly p₁ p₂
  have hWitnessRaw : (fun u => bitLoop (klStepBit p₁ p₂ sPoly) (twoQ.eval (uX u).length) u) ∈ C.funs :=
    C.bitLoop_fun twoQ hStepBit huX
  have hWitnessZ : klWitnessZ p₁ p₂ sPoly ∈ C.funs :=
    C.comp_fun C.decodeZ_fun hWitnessRaw
  have huXY : (fun u => pairBits (uX u) (uY u)) ∈ C.funs := C.pair_fun huX huY
  exact C.and_mem (C.len_le_poly_mem p₂ hWitnessZ huXY)
    (C.comp_lang hV (C.pair_fun huXY hWitnessZ))

/-- **Karp–Lipton Level-2 Collapse (`NP ⊆ P/poly → Π₂ᵖ ⊆ Σ₂ᵖ`):**
If every language in `SigmaP C 1` has polynomial-size circuits, then `PiP C 2 ⊆ SigmaP C 2`
(hence `SigmaP C 2 = PiP C 2`).

Proof via prefix-extension self-reduction: for `L ∈ PiP C 2`, the fixed-length witness prefix
extension problem `klPrefExtLang` lies in `SigmaP C 1 ⊆ HasPolyCircuits`. The `Σ₂` algorithm
existentially guesses a polynomial-size circuit `D` for `klPrefExtLang` at input length `M(|x|)`,
and universally checks over all `y` (`|y| ≤ p₁(|x|)`) that running the deterministic bit-by-bit
self-reduction loop with `D` outputs a genuine valid witness `z` satisfying `V(x, y, z) = true`. -/
theorem karp_lipton_pi2_subset_sigma2 (C : PolyPredClass)
    (hNP : SigmaP C 1 ⊆ HasPolyCircuits) :
    PiP C 2 ⊆ SigmaP C 2 := by
  rintro L ⟨p₁, R, hRSig1, hSpecL⟩
  rcases hRSig1 with ⟨p₂, V, hV, hSpecR⟩
  have hPrefExt_NP : klPrefExtLang p₁ p₂ V ∈ SigmaP C 1 := klPrefExtLang_mem_sigmaP1 C p₁ p₂ hV
  obtain ⟨sPoly, hCirc⟩ := hNP hPrefExt_NP
  let M := klQueryLenPoly p₁ p₂
  let sComp := sPoly.comp M
  have hCheckValid : klCheckValid p₁ p₂ sPoly V ∈ C.langs :=
    klCheckValid_mem_langs C p₁ p₂ sPoly hV
  -- Guard `klCheckValid` by `y.length ≤ p₁(|x|)` so `∀ y` over `|y| ≤ p₁(|z|)` is exact:
  let uX : List Bool → List Bool := fun u => (unpairBits (unpairBits u).1).1
  let uY : List Bool → List Bool := fun u => (unpairBits u).2
  have huX : uX ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have huY : uY ∈ C.funs := C.snd_unpair_fun
  let guardY : List Bool → Bool := complLang fun u => decide ((uY u).length ≤ p₁.eval (uX u).length)
  have hGuardY : guardY ∈ C.langs := C.not_mem (C.len_le_poly_mem p₁ huY huX)
  let checkGuarded : List Bool → Bool := fun u => guardY u || klCheckValid p₁ p₂ sPoly V u
  have hCheckGuarded : checkGuarded ∈ C.langs := C.or_mem hGuardY hCheckValid
  -- Define the `Π₁` language `U` on `z` (representing `pairBits x encD`):
  let U : List Bool → Bool := fun z =>
    decide (∀ len : Fin (p₁.eval (unpairBits z).1.length + 1),
      ∀ yVec : Fin len.1 → Bool, klCheckValid p₁ p₂ sPoly V (pairBits z (List.ofFn yVec)) = true)
  have hU_Pi1 : U ∈ PiP C 1 := by
    refine ⟨p₁, checkGuarded, hCheckGuarded, fun z => ?_⟩
    simp only [U, checkGuarded, guardY, complLang_apply, uX, uY, unpairBits_pairBits,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hall y _
      by_cases hy : y.length ≤ p₁.eval (unpairBits z).1.length
      · right
        have hY := hall ⟨y.length, Nat.lt_succ_of_le hy⟩ (listToVec y.length y)
        rw [ofFn_listToVec y rfl] at hY
        exact hY
      · left; exact hy
    · intro hall len yVec
      have hLen : (List.ofFn yVec).length ≤ p₁.eval (unpairBits z).1.length := by
        simp; omega
      have hBoundZ : (List.ofFn yVec).length ≤ p₁.eval z.length :=
        le_trans hLen (poly_eval_mono p₁ (unpairBits_fst_length_le z))
      rcases hall (List.ofFn yVec) hBoundZ with hNot | hOk
      · exact False.elim (hNot hLen)
      · exact hOk
  -- Polynomial bounding the encoding length `circuitEncLen (M n) (sComp n)`:
  let encPoly : Polynomial ℕ :=
    sComp * (Polynomial.C 3 + Polynomial.C 2 * (M + sComp)) + (M + sComp)
  refine ⟨encPoly, U, hU_Pi1, fun x => ?_⟩
  rw [hSpecL x]
  constructor
  · -- Completeness: `L x = true` ⇒ pick the honest circuit `D` for `klPrefExtLang` at length `M(|x|)`!
    intro hAllY
    obtain ⟨D_honest, hD_honest⟩ := hCirc (M.eval x.length)
    have hSEq : sPoly.eval (M.eval x.length) = sComp.eval x.length := by
      simp [sComp, Polynomial.eval_comp]
    let D : PHCircuit (M.eval x.length) (sComp.eval x.length) :=
      { gates := fun k => D_honest.gates ⟨k.1, by omega⟩
        out := ⟨D_honest.out.1, by omega⟩ }
    have hDEval : ∀ v : Fin (M.eval x.length) → Bool,
        D.eval v = klPrefExtLang p₁ p₂ V (List.ofFn v) := by
      intro v
      dsimp only [D, PHCircuit.eval]
      have hC := evalWires_congr
        (fun k : Fin (sComp.eval x.length) => D_honest.gates ⟨k.1, by omega⟩)
        D_honest.gates v (sComp.eval x.length) le_rfl (by omega) (fun k _ => rfl)
      rw [hC]
      have hCast : evalWires D_honest.gates v (sComp.eval x.length) (by omega)
          ⟨D_honest.out.1, by omega⟩ = D_honest.eval v := by
        dsimp only [PHCircuit.eval]
        generalize_proofs h1 h2
        revert h1 h2
        rw [← hSEq]
        intro _ _
        rfl
      rw [hCast, hD_honest]
    let encD := encodeCircuit D
    refine ⟨encD, ?_, ?_⟩
    · rw [encodeCircuit_length]
      simp [circuitEncLen, gateEncLen, encPoly]
    · simp only [U, decide_eq_true_eq]
      intro len yVec
      let y := List.ofFn yVec
      have hyLen : y.length ≤ p₁.eval x.length := by
        have hLenU := len.2
        simp only [unpairBits_pairBits] at hLenU
        dsimp only [y]
        simp only [List.length_ofFn]
        omega
      obtain ⟨z₀, hz₀Len, hVz₀⟩ := (hSpecR (pairBits x y)).mp (hAllY y hyLen)
      have hPairLen : (pairBits x y).length ≤ 2 * x.length + 2 + p₁.eval x.length := by
        rw [pairBits_length]; omega
      set qx := (klWitnessBoundPoly p₁ p₂).eval x.length
      have hz₀Q : z₀.length ≤ qx := by
        refine le_trans hz₀Len ?_
        dsimp only [qx, klWitnessBoundPoly]
        rw [Polynomial.eval_comp]
        have hEval : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁).eval x.length =
            2 * x.length + 2 + p₁.eval x.length := by
          simp [Polynomial.eval_add, Polynomial.eval_mul]
        rw [hEval]
        exact poly_eval_mono p₂ hPairLen
      let u := pairBits (pairBits x encD) y
      have hLoopInv : ∀ (k : ℕ), k ≤ 2 * qx →
          ∃ suf : List Bool, suf.length = 2 * qx - k ∧
            (decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) k u ++ suf)).length ≤
              p₂.eval (pairBits x y).length ∧
            V (pairBits (pairBits x y)
              (decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) k u ++ suf))) = true := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨encodeZ qx z₀, ?_, ?_, ?_⟩
          · rw [encodeZ_length _ _ hz₀Q]; omega
          · simpa [bitLoop, decodeZ_encodeZ] using hz₀Len
          · simpa [bitLoop, decodeZ_encodeZ] using hVz₀
        | succ k ih =>
          intro hk
          obtain ⟨suf, hSufLen, hZLen, hVTrue⟩ := ih (Nat.le_of_succ_le hk)
          let acc := bitLoop (klStepBit p₁ p₂ sPoly) k u
          have hAccLen : acc.length = k := bitLoop_length (klStepBit p₁ p₂ sPoly) k u
          have hQueryLen : (klPrefixQuery p₁ p₂ (pairBits u acc)).length = M.eval x.length :=
            klPrefixQuery_length_exact p₁ p₂ x encD y acc hyLen (by omega)
          have hStepEval : klStepBit p₁ p₂ sPoly (pairBits u acc) =
              klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) := by
            dsimp only [u, encD]
            rw [klStepBit_encodeCircuit p₁ p₂ sPoly x y acc D, hDEval,
              ofFn_listToVec _ hQueryLen]
          have hPrefIff : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true ↔
              ∃ suf' : List Bool, suf'.length = 2 * qx - (k + 1) ∧
                (decodeZ ((acc ++ [true]) ++ suf')).length ≤ p₂.eval (pairBits x y).length ∧
                V (pairBits (pairBits x y) (decodeZ ((acc ++ [true]) ++ suf'))) = true := by
            have h := klPrefExtLang_klPrefixQuery p₁ p₂ V x encD y acc (by omega)
            simpa [u, qx, hAccLen] using h
          dsimp only [bitLoop]
          cases hBit : klStepBit p₁ p₂ sPoly (pairBits u acc)
          · cases suf with
            | nil =>
              simp at hSufLen
              omega
            | cons b rest =>
              cases b with
              | true =>
                have hPrefTrue : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true :=
                  hPrefIff.mpr ⟨rest, by simp at hSufLen; omega,
                    by simpa [List.append_assoc] using hZLen,
                    by simpa [List.append_assoc] using hVTrue⟩
                rw [hStepEval, hPrefTrue] at hBit
                exact Bool.noConfusion hBit
              | false =>
                refine ⟨rest, by simp at hSufLen; omega,
                  by simpa [acc, List.append_assoc] using hZLen,
                  by simpa [acc, List.append_assoc] using hVTrue⟩
          · have hPrefTrue : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true := by
              rw [← hStepEval, hBit]
            exact hPrefIff.mp hPrefTrue
      obtain ⟨suf, hSufLen, hZLen, hVTrue⟩ := hLoopInv (2 * qx) le_rfl
      have hSufNil : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hSufNil
      simp only [List.append_nil] at hZLen hVTrue
      unfold klCheckValid klWitnessZ
      simp only [unpairBits_pairBits, Polynomial.eval_mul, Polynomial.eval_C,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hZLen, hVTrue⟩
  · -- Soundness: any circuit `encD` passing `U` witnesses `∀ y, |y| ≤ p₁(|x|) → R (pairBits x y) = true`!
    rintro ⟨encD, _, hUtrue⟩ y hy
    simp only [U, decide_eq_true_eq] at hUtrue
    have hy' : y.length < p₁.eval (unpairBits (pairBits x encD)).1.length + 1 := by
      simp only [unpairBits_pairBits]
      omega
    have hCheck := hUtrue ⟨y.length, hy'⟩ (listToVec y.length y)
    rw [ofFn_listToVec y rfl] at hCheck
    unfold klCheckValid at hCheck
    simp only [unpairBits_pairBits, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    exact (hSpecR (pairBits x y)).mpr
      ⟨klWitnessZ p₁ p₂ sPoly (pairBits (pairBits x encD) y), hCheck.1, hCheck.2⟩


end ComplexityTheory.PolynomialHierarchy

open BitstringEncoding Computability StateTransition Turing
open ComplexityTheory.PolynomialHierarchy

namespace ComplexityTheory.ConcretePolynomialHierarchy

/-!
## Section 1: Generic `FinTM2` Bool-Stack Macros and Loop Lemmas
-/

section BoolStackMacros

private abbrev BoolState := Option Bool × Option Bool

private def evalsTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

private lemma update_mkStk_inl {K_H : Type} [DecidableEq K_H] {Γ_H : K_H → Type} {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

/-- Standard `TM2.Stmt` for draining stack `src`, jumping to `next` (or halting if `none`). -/
private def stmtDrain {K Λ : Type} (src : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto fun _ => self))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` reversing stack `src` onto stack `dst`. -/
private def stmtRevMove {K Λ : Type} (src dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.load (fun _ => (none, none)) (.goto fun _ => self)))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` copying stack `src` (in reverse) onto both `dst1` and `dst2`. -/
private def stmtCopyRev {K Λ : Type} (src dst1 dst2 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop src (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst1 (fun v => v.1.getD false)
        (.push dst2 (fun v => v.1.getD false)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

/-- Standard `TM2.Stmt` unpairing `unpairBits (S src)` into `dst1` (reversed) and `src` (second component). -/
private def stmtUnpair {K Λ : Type} (src dst1 : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  let exitStmt : TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
    .load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)
  .pop src (fun _ o1 => (o1, none))
    (.branch (fun v => v.1 == some true)
      (.pop src (fun v o2 => (v.1, o2))
        (.branch (fun v => v.2.isSome)
          (.push dst1 (fun v => v.2.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => self)))
          (.push src (fun _ => true) exitStmt)))
      (.branch (fun v => v.1 == some false)
        (.pop src (fun v o2 => (v.1, o2))
          (.branch (fun v => v.2 == some false)
            exitStmt
            (.branch (fun v => v.2 == some true)
              (.push src (fun _ => true) (.push src (fun _ => false) exitStmt))
              (.push src (fun _ => false) exitStmt))))
        exitStmt))

/-- Standard `TM2.Stmt` encoding `srcRev` (reversed) via `encodeChunk` onto `dst`. -/
private def stmtEncodeChunkRev {K Λ : Type} (srcRev dst : K) (self : Λ) (next : Option Λ) :
    TM2.Stmt (fun _ : K => Bool) Λ BoolState :=
  .pop srcRev (fun _ o => (o, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun _ => true)
          (.load (fun _ => (none, none)) (.goto fun _ => self))))
      (.load (fun _ => (none, none)) (match next with | some l => .goto (fun _ => l) | none => .halt)))

private lemma stepAux_exit {K Λ : Type} [DecidableEq K] (next : Option Λ)
    (v : BoolState) (S : K → List Bool) :
    TM2.stepAux
      (match next with | some l => .goto (fun _ => l) | none => .halt :
        TM2.Stmt (fun _ : K => Bool) Λ BoolState) v S =
      ⟨next, v, S⟩ := by
  cases next <;> rfl

private def evalsToInTime_drain {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src : K) (self : Λ) (next : Option Λ)
    (hm : m self = stmtDrain src self next) :
    ∀ (xs : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update S src xs⟩
        (some ⟨next, (none, none), Function.update S src []⟩)
        (xs.length + 1)
  | [], S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src []⟩ =
          some ⟨next, (none, none), Function.update S src []⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, S =>
      have hstep : TM2.step m ⟨some self, (none, none), Function.update S src (b :: xs)⟩ =
          some ⟨some self, (none, none), Function.update S src xs⟩ := by
        simp only [TM2.step, hm, stmtDrain, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
      evalsToInTime_step hstep (evalsToInTime_drain m src self next hm xs S)

private def evalsToInTime_revMove {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst : K) (hne : src ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtRevMove src dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) src xs⟩
        (some ⟨next, (none, none), Function.update (Function.update S dst (xs.reverse ++ acc)) src []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) src []⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (b :: acc)) src xs⟩ := by
        simp only [TM2.step, hm, stmtRevMove, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_revMove m src dst hne self next hm xs (b :: acc) S
      have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_copyRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 dst2 : K) (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (self : Λ) (next : Option Λ)
    (hm : m self = stmtCopyRev src dst1 dst2 self next) :
    ∀ (xs acc1 acc2 : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none),
          Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update (Function.update S dst2 (xs.reverse ++ acc2))
            dst1 (xs.reverse ++ acc1)) src []⟩)
        (xs.length + 1)
  | [], acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src []⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc1, acc2, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 acc2) dst1 acc1) src (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update (Function.update S dst2 (b :: acc2))
              dst1 (b :: acc1)) src xs⟩ := by
        simp only [TM2.step, hm, stmtCopyRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
          Function.update_of_ne h12.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = src
        · subst hk; simp [h1, h2]
        · by_cases hk1 : k = dst1
          · subst hk1; simp [h1.symm, h12]
          · by_cases hk2 : k = dst2
            · subst hk2; simp [h2.symm, h12.symm]
            · simp [hk, hk1, hk2]
      have hrest := evalsToInTime_copyRev m src dst1 dst2 h1 h2 h12 self next hm xs (b :: acc1) (b :: acc2) S
      have hrev1 : xs.reverse ++ b :: acc1 = (b :: xs).reverse ++ acc1 := by simp
      have hrev2 : xs.reverse ++ b :: acc2 = (b :: xs).reverse ++ acc2 := by simp
      rw [hrev1, hrev2] at hrest
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_unpair {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (src dst1 : K) (hne : src ≠ dst1) (self : Λ) (next : Option Λ)
    (hm : m self = stmtUnpair src dst1 self next) :
    ∀ (z acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src z⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst1 ((unpairBits z).1.reverse ++ acc))
            src (unpairBits z).2⟩)
        ((unpairBits z).1.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src []⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_nil, List.tail_nil, Function.update_idem]
        simp only [show ((none : Option Bool) == some true) = false from rfl,
          show ((none : Option Bool) == some false) = false from rfl, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [true], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [true]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
          Function.update_idem, Option.isSome_none, beq_self_eq_true, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | [false], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src [false]⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((none : Option Bool) == some false) = false from rfl,
          show ((none : Option Bool) == some true) = false from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: false :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: false :: rest)⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst1 acc) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: true :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ =
          some ⟨next, (none, none),
            Function.update (Function.update S dst1 acc) src (false :: true :: rest)⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, Function.update_idem]
        simp only [show ((some false : Option Bool) == some true) = false from rfl,
          show ((some false : Option Bool) == some false) = true from rfl,
          show ((some true : Option Bool) == some false) = false from rfl,
          show ((some true : Option Bool) == some true) = true from rfl, cond_true, cond_false]
        rw [stepAux_exit]
      simpa [unpairBits] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | true :: b :: rest, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst1 acc) src (true :: b :: rest)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst1 (b :: acc)) src rest⟩ := by
        simp only [TM2.step, hm, stmtUnpair, TM2.stepAux, Function.update_self,
          List.head?_cons, List.tail_cons, beq_self_eq_true, Option.isSome_some,
          Option.getD_some, cond_true, Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        rw [Function.update_comm hne, Function.update_idem]
      have hrest := evalsToInTime_unpair m src dst1 hne self next hm rest (b :: acc) S
      have hrev : (unpairBits rest).1.reverse ++ b :: acc =
          (unpairBits (true :: b :: rest)).1.reverse ++ acc := by
        simp [unpairBits]
      have hlen : (unpairBits (true :: b :: rest)).1.length + 1 =
          ((unpairBits rest).1.length + 1) + 1 := by
        simp [unpairBits]
      rw [hrev] at hrest
      rw [hlen]
      exact evalsToInTime_step hstep hrest

private def evalsToInTime_encodeChunkRev {K Λ : Type} [DecidableEq K]
    (m : Λ → TM2.Stmt (fun _ : K => Bool) Λ BoolState)
    (srcRev dst : K) (hne : srcRev ≠ dst) (self : Λ) (next : Option Λ)
    (hm : m self = stmtEncodeChunkRev srcRev dst self next) :
    ∀ (xs acc : List Bool) (S : K → List Bool),
      EvalsToInTime (TM2.step m)
        ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev xs⟩
        (some ⟨next, (none, none),
          Function.update (Function.update S dst (encodeChunk xs.reverse ++ acc)) srcRev []⟩)
        (xs.length + 1)
  | [], acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ =
          some ⟨next, (none, none), Function.update (Function.update S dst acc) srcRev []⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
        rw [stepAux_exit]
      simpa [encodeChunk] using evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, acc, S => by
      have hstep : TM2.step m
          ⟨some self, (none, none),
            Function.update (Function.update S dst acc) srcRev (b :: xs)⟩ =
          some ⟨some self, (none, none),
            Function.update (Function.update S dst (true :: b :: acc)) srcRev xs⟩ := by
        simp only [TM2.step, hm, stmtEncodeChunkRev, TM2.stepAux, Function.update_self,
          List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
          Function.update_idem, Function.update_of_ne hne.symm]
        congr 1; congr 1
        funext k
        by_cases hk : k = srcRev
        · subst hk; simp [hne]
        · by_cases hkd : k = dst
          · subst hkd; simp [hne.symm]
          · simp [hk, hkd]
      have hrest := evalsToInTime_encodeChunkRev m srcRev dst hne self next hm xs (true :: b :: acc) S
      have henc : encodeChunk xs.reverse ++ true :: b :: acc =
          encodeChunk (b :: xs).reverse ++ acc := by
        simp [encodeChunk, List.flatMap_append]
      rw [henc] at hrest
      exact evalsToInTime_step hstep hrest

end BoolStackMacros

/-!
## Section 2: Encoding Bridges (`bitEncode ↔ id` and `Prod ↔ pairBits`)
-/

section EncodingBridges

/-- Raw polynomial-time computable function on `List Bool`. -/
def IsRawPolyFun (f : List Bool → List Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- Raw polynomial-time decidable language on `List Bool`. -/
def IsRawPolyLang (L : List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b => [b]) L)

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_listBool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons]
      omega

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

/-- `TM2ComputableInPolyTime` expanding raw `l : List Bool` to `bitEncode l`. -/
private noncomputable def rawToBitTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) bitEncode id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 1 (fun _ => true)
                  (.push 1 (fun v => v.1.getD false)
                    (.push 1 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hexp : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 l⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 ((bitEncode l).reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (b :: l)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (false :: b :: true :: acc)) 0 l⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 l⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 (bitEncode l)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hexp l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 (bitEncode l).reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 (bitEncode l).reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl (bitEncode l).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }

/-- `TM2ComputableInPolyTime` decoding `bitEncode l` back to raw `l : List Bool`. -/
private noncomputable def bitToRawTM :
    TM2ComputableInPolyTime bitEncode (id : List Bool → List Bool) id := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hdec : ∀ (l acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode l)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (l.reverse ++ acc)) 0 []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 0, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode (b :: l))⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode l)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 (bitEncode l)⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun l) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 l) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hdec l [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 l.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 l.reverse := by
        funext k; fin_cases k <;> simp
      rw [hmid] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl l.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [bitEncode_listBool_length, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      omega }

/-- `IsPolyTime` on `List Bool → List Bool` is equivalent to `IsRawPolyFun`. -/
theorem isPolyTime_iff_isRawPolyFun (f : List Bool → List Bool) :
    IsPolyTime f ↔ IsRawPolyFun f := by
  constructor
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp rawToBitTM hf
    obtain ⟨h2⟩ := TM2ComputableInPolyTime.comp h1 bitToRawTM
    exact ⟨h2⟩
  · rintro ⟨hf⟩
    obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp bitToRawTM hf
    obtain ⟨h2⟩ := TM2ComputableInPolyTime.comp h1 rawToBitTM
    exact ⟨h2⟩

/-- `IsPolyTime` on `List Bool → Bool` is equivalent to `IsRawPolyLang`. -/
theorem isPolyTime_iff_isRawPolyLang (L : List Bool → Bool) :
    IsPolyTime L ↔ IsRawPolyLang L := by
  constructor
  · rintro ⟨hL⟩
    exact TM2ComputableInPolyTime.comp rawToBitTM hL
  · rintro ⟨hL⟩
    exact TM2ComputableInPolyTime.comp bitToRawTM hL

/-- Transcoder from `bitEncode (x, y)` to raw `pairBits x y`. -/
private noncomputable def pairProdToPairBitsTM :
    TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (id : List Bool → List Bool) (fun p => pairBits p.1 p.2) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1 == some true)
                (.pop 0 (fun v _ => v)
                  (.pop 0 (fun v _ => v)
                    (.pop 0 (fun _ o => (o, none))
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun v => v.1.getD false)
                              (.load (fun _ => (none, none)) (.goto fun _ => 0)))))))))
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
        | 1 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 2)))
        | 2 => stmtRevMove 1 2 2 none }
  have hreadX : ∀ (x rest acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none),
          Function.update (Function.update S 1 acc) 0 (delimit (bitEncode x) ++ rest)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (false :: false :: (encodeChunk x).reverse ++ acc))
            0 rest⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode ([] : List Bool)) ++ rest)⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (false :: false :: acc)) 0 rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_nil,
            List.cons_append, List.nil_append, Function.update_self, List.head?_cons,
            List.tail_cons, Function.update_idem]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [show encodeChunk [] = [] from rfl, List.reverse_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode (b :: x)) ++ rest)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: true :: acc)) 0
                (delimit (bitEncode x) ++ rest)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_cons,
            List.cons_append, Function.update_self, List.head?_cons, List.tail_cons,
            beq_self_eq_true, cond_true, Option.getD_some, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih rest (b :: true :: acc) S
        have heq : false :: false :: (encodeChunk x).reverse ++ b :: true :: acc =
            false :: false :: (encodeChunk (b :: x)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadY : ∀ (y acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode y)⟩
        (some ⟨some 2, (none, none),
          Function.update (Function.update S 1 (y.reverse ++ acc)) 0 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 2, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode (b :: y))⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode y)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : y.reverse ++ b :: acc = (b :: y).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      rcases p with ⟨x, y⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, y))) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0
              (delimit (bitEncode x) ++ bitEncode y)⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm, bitEncode, toEncoding]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x y)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 2 (pairBits x y)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hreadX x (bitEncode y) [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := hreadY y (false :: false :: (encodeChunk x).reverse) (fun _ => [])
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1
            (y.reverse ++ false :: false :: (encodeChunk x).reverse)) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1
            (pairBits x y).reverse := by
        funext k; fin_cases k <;> simp [pairBits, List.append_assoc]
      rw [hmid] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 2 (by decide) 2 none rfl
        (pairBits x y).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hchain := evalsTrans (evalsTrans hp1 hp2) hp3
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hlen : (bitEncode (x, y)).length = 6 * x.length + 1 + 3 * y.length := by
        change (delimit (bitEncode x) ++ bitEncode y).length = _
        rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [pairBits_length, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hlen]
      omega }

/-- Transcoder from raw `z : List Bool` to `bitEncode (unpairBits z)`. -/
private noncomputable def pairBitsToPairProdTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool × List Bool → List Bool) unpairBits := by
  let tm : FinTM2 :=
    { K := Fin 5
      k₀ := 0
      k₁ := 4
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.push 3 (fun _ => true)
                      (.push 3 (fun v => v.1.getD false)
                        (.push 3 (fun _ => true)
                          (.push 3 (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => 2))))))))
                (.push 3 (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun v => v.1.getD false)
                    (.push 3 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 3)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 4 => stmtRevMove 3 4 4 none }
  have hencX : ∀ (x acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 x⟩
        (some ⟨some 3, (none, none),
          Function.update (Function.update S 3 ((delimit (bitEncode x)).reverse ++ acc)) 2 []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 []⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: acc)) 2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [delimit_bitEncode_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 (b :: x)⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 3
                (false :: true :: b :: true :: true :: true :: acc)) 2 x⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) S
        have heq : (delimit (bitEncode x)).reverse ++
              false :: true :: b :: true :: true :: true :: acc =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hencY : ∀ (y acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 y⟩
        (some ⟨some 4, (none, none),
          Function.update (Function.update S 3 ((bitEncode y).reverse ++ acc)) 0 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ =
            some ⟨some 4, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 3, (none, none), Function.update (Function.update S 3 acc) 0 (b :: y)⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: b :: true :: acc)) 0 y⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode y).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: y)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 13 * Polynomial.X + Polynomial.C 6
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (unpairBits z))) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 4 (bitEncode (x, y))) 3 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm, x, y]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 2 x) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y) 3 []) 2 x := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := hencX x [] (Function.update (fun _ => []) 0 y)
      simp only [List.append_nil] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 y)
            3 (delimit (bitEncode x)).reverse) 2 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 (delimit (bitEncode x)).reverse) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := hencY y (delimit (bitEncode x)).reverse (fun _ => [])
      have hm4 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 ((bitEncode y).reverse ++ (delimit (bitEncode x)).reverse)) 0 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 [])
            3 (bitEncode (x, y)).reverse := by
        funext k; fin_cases k <;> simp [bitEncode, toEncoding]
      rw [hm4] at hp4
      have hp5 := evalsToInTime_revMove tm.m 3 4 (by decide) 4 none rfl
        (bitEncode (x, y)).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hblen : (bitEncode (x, y)).length = 6 * x.length + 1 + 3 * y.length := by
        change (delimit (bitEncode x) ++ bitEncode y).length = _
        rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hblen]
      dsimp only [x, y] at hx hy ⊢
      omega }

/-- Bridge between `IsPolyTime` on `List Bool × List Bool → Bool` and `IsPolyTime` on `List Bool → Bool` via `pairBits`/`unpairBits`. -/
theorem isPolyTime_prod_to_pairBits {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (R ∘ unpairBits) := by
  obtain ⟨mR⟩ := hR
  obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp bitToRawTM pairBitsToPairProdTM
  exact TM2ComputableInPolyTime.comp h1 mR

theorem isPolyTime_pairBits_to_prod {R : List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun p : List Bool × List Bool => R (pairBits p.1 p.2)) := by
  obtain ⟨mR⟩ := hR
  obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp pairProdToPairBitsTM rawToBitTM
  exact TM2ComputableInPolyTime.comp h1 mR

end EncodingBridges

/-!
## Section 3: Subroutine-Embedding Combinators (`raw_onSnd_fun` and `raw_bitLoop_fun`)
-/

section SubroutineCombinators

private lemma initList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₀)) :
    (initList M l).stk = Function.update (fun _ => []) M.k₀ l := by
  funext k
  unfold initList
  dsimp only
  by_cases hk : k = M.k₀
  · subst hk; simp
  · simp [hk]

private lemma haltList_stk_eq_update (M : FinTM2) (l : List (M.Γ M.k₁)) :
    (haltList M l).stk = Function.update (fun _ => []) M.k₁ l := by
  funext k
  unfold haltList
  dsimp only
  by_cases hk : k = M.k₁
  · subst hk; simp
  · simp [hk]

/-- Lift a single-label pure-Bool loop (`Λ = Unit`, halting on exit) into the host half of
`(K_H ⊕ M.K, Λ_H ⊕ M.Λ, BoolState × M.σ)`, mapping loop back to `Sum.inl self` and `.halt` to `ret`. -/
private def embedHostLoop {K_H Λ_H : Type} {M : FinTM2} (self : Λ_H) (ret : Option Λ_H) :
    TM2.Stmt (fun _ : K_H => Bool) Unit BoolState →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (embedHostLoop self ret q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (embedHostLoop self ret q)
  | .load f q => .load (fun s => (f s.1, s.2)) (embedHostLoop self ret q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (embedHostLoop self ret q₁) (embedHostLoop self ret q₂)
  | .goto _ => .goto (fun _ => .inl self)
  | .halt => match ret with | some l => .goto (fun _ => .inl l) | none => .halt

private lemma stepAux_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (v_H : BoolState) (v_M : M.σ)
    (S_H : K_H → List Bool) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_H S_H
    TM2.stepAux (embedHostLoop (M := M) self ret q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨r.l.elim (ret.map Sum.inl) (fun _ => some (.inl self)), (r.var, v_M), mkStk r.stk S_M⟩ := by
  induction q generalizing v_H S_H with
  | push k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih v_H (Function.update S_H k (f v_H :: S_H k))
  | peek k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      exact ih (f v_H (S_H k).head?) S_H
  | pop k f q ih =>
      simp only [embedHostLoop, TM2.stepAux, mkStk]
      erw [update_mkStk_inl]
      exact ih (f v_H (S_H k).head?) (Function.update S_H k (S_H k).tail)
  | load f q ih =>
      simp only [embedHostLoop, TM2.stepAux]
      exact ih (f v_H) S_H
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedHostLoop, TM2.stepAux]
      cases f v_H
      · exact ih₂ v_H S_H
      · exact ih₁ v_H S_H
  | goto _ =>
      simp [embedHostLoop, TM2.stepAux]
  | halt =>
      cases ret <;> simp [embedHostLoop, TM2.stepAux]

private lemma iterate_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ (steps : ℕ) (v_H v_H' : BoolState) (S_H S_H' : K_H → List Bool),
      (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps] (some ⟨some (), v_H, S_H⟩) =
        some ⟨none, v_H', S_H'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro v_H v_H' S_H S_H' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro v_H v_H' S_H S_H' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps]
        (TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hPstep : TM2.step (fun _ : Unit => q_pure) ⟨some (), v_H, S_H⟩ =
          some (TM2.stepAux q_pure v_H S_H) := rfl
      have hHstep : TM2.step m_host ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedHostLoop (M := M) self ret q_pure) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hPstep] at h
      rw [hHstep, stepAux_embedHostLoop]
      rcases hr : TM2.stepAux q_pure v_H S_H with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind (TM2.step (fun _ : Unit => q_pure)))^[steps']
                (TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩) = _ at h
              have hnone : TM2.step (fun _ : Unit => q_pure) ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some u =>
          cases u
          exact ih rv v_H' rs S_H' h

private def evalsToInTime_embedHostLoop {K_H Λ_H : Type} [DecidableEq K_H] {M : FinTM2}
    (self : Λ_H) (ret : Option Λ_H)
    (q_pure : TM2.Stmt (fun _ : K_H => Bool) Unit BoolState)
    (m_host : Λ_H ⊕ M.Λ →
      TM2.Stmt (Sum.elim (fun _ : K_H => Bool) M.Γ) (Λ_H ⊕ M.Λ) (BoolState × M.σ))
    (hm : m_host (.inl self) = embedHostLoop (M := M) self ret q_pure)
    (v_M : M.σ) (S_M : ∀ k : M.K, List (M.Γ k))
    {v_H v_H' : BoolState} {S_H S_H' : K_H → List Bool} {t : ℕ}
    (h : EvalsToInTime (TM2.step (fun _ : Unit => q_pure))
      ⟨some (), v_H, S_H⟩ (some ⟨none, v_H', S_H'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inl self), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨ret.map Sum.inl, (v_H', v_M), mkStk S_H' S_M⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_embedHostLoop self ret q_pure m_host hm v_M S_M h.steps v_H v_H' S_H S_H' h.evals_in_steps
  steps_le_m := h.steps_le_m

/-- **Combinator 1 (`raw_onSnd_fun`):**
If `f : List Bool → List Bool` is raw polynomial-time computable, then so is
`fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)`. -/
theorem raw_onSnd_fun {f : List Bool → List Bool} (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => pairBits (unpairBits z).1 (f (unpairBits z).2)) := by
  obtain ⟨h⟩ := hf
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks: 0 = inp, 1 = xRev, 2 = scr, 3 = out.
  -- Host labels: 0 = unpair, 1 = revToScr, 2 = loadM, 3 = afterM, 4 = revMOut, 5 = prepPair, 6 = encX.
  let tm : FinTM2 :=
    { K := Fin 4 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 3
      Γ := Sum.elim (fun _ : Fin 4 => Bool) M.Γ
      Λ := Fin 7 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => FinTM2.embedStmt (Γ_H := fun _ : Fin 4 => Bool) (fun _ => (3 : Fin 7)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 => embedHostLoop (M := M) 1 (some 2) (stmtRevMove 0 2 () none)
        | .inl 2 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 => embedHostLoop (M := M) 4 (some 5) (stmtRevMove 2 3 () none)
        | .inl 5 =>
            .push (Sum.inl 3) (fun _ => false)
              (.push (Sum.inl 3) (fun _ => false)
                (.goto fun _ => .inl 6))
        | .inl 6 => embedHostLoop (M := M) 6 none (stmtEncodeChunkRev 1 3 () none) }
  have hload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 xs)
            (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ acc).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 [])
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_nil, Option.isSome_none, cond_false,
            List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          simp only [Function.update_idem]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: xs))
                (Function.update (fun _ => []) M.k₀ (acc.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 xs)
                (Function.update (fun _ => []) M.k₀ ((b :: acc).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_cons, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr]
          simp only [Function.update_idem, mkStk, Function.update_self, List.map_cons]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunload : ∀ (xs acc : List Bool) (S_H : Fin 4 → List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 acc)
            (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (Function.update S_H 2 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ([].map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_nil, Function.update_self, List.head?_nil, Option.map_none,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp only [Function.update_eq_self]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S_H
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 acc)
                (Function.update (fun _ => []) M.k₁ ((b :: xs).map h.outputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (Function.update S_H 2 (b :: acc))
                (Function.update (fun _ => []) M.k₁ (xs.map h.outputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [List.map_cons, Function.update_self, List.head?_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl]
          simp [Function.update_idem, mkStk]
        have hrest := ih (b :: acc) S_H
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 7 + h.time + Polynomial.C 2 * h.outputPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x (f y))) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (pairBits x (f y))) 1 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> xRev = x.reverse, inp = y
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 7) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      -- Phase 2: revMove inp -> scr (scr = y.reverse)
      have hp2 := evalsToInTime_embedHostLoop (M := M) (1 : Fin 7) (some 2)
        (stmtRevMove 0 2 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 0 2 () none) 0 2 (by decide) () none rfl
          y [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.append_nil, Option.map_some] at hp2
      have hm2 : mkStk (Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse) 0 [])
            (fun _ => [] : ∀ k : M.K, List (M.Γ k)) =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 y.reverse)
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · simp
      rw [hm2] at hp2
      -- Phase 3: loadM scr -> M.k₀
      have hp3 := hload y.reverse [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [] =
          Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: run embedded M
      have hMraw := h.outputsFun y
      have hp4 := FinTM2.evalsToInTime_embed (Γ_H := fun _ : Fin 4 => Bool) (M := M)
        (fun _ => (3 : Fin 7)) tm.m (fun _ => rfl) (none, none)
        (Function.update (fun _ => []) 1 x.reverse) hMraw
      change EvalsToInTime tm.step
        ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (initList M (List.map h.inputAlphabet.invFun y)).stk⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (Function.update (fun _ => []) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk⟩)
        (h.time.eval y.length) at hp4
      rw [initList_stk_eq_update] at hp4
      have hm4 : mkStk (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse)
            (haltList M (List.map h.outputAlphabet.invFun (f y))).stk =
          mkStk (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 [])
            (Function.update (fun _ => []) M.k₁ ((f y).map h.outputAlphabet.invFun)) := by
        congr 1
        · funext k; fin_cases k <;> simp
        · exact haltList_stk_eq_update M _
      rw [hm4] at hp4
      -- Phase 5: unload M.k₁ -> scr (scr = (f y).reverse)
      have hp5 := hunload (f y) [] (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp5
      have hm5 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 2 (f y).reverse =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 []) 2 (f y).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm5] at hp5
      -- Phase 6: revMove scr -> out (out = f y)
      have hp6 := evalsToInTime_embedHostLoop (M := M) (4 : Fin 7) (some 5)
        (stmtRevMove 2 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 2 3 () none) 2 3 (by decide) () none rfl
          (f y).reverse [] (Function.update (fun _ => []) 1 x.reverse))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_some] at hp6
      have hm6 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 3 (f y)) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 (f y)) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm6] at hp6
      -- Phase 7: prepPair (push false, false onto out)
      have hstep7 : tm.step
          ⟨some (Sum.inl 5), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (f y)) 1 x.reverse) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 6), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 3 (false :: false :: f y)) 1 x.reverse) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
        dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
        congr 1; congr 1
        erw [update_mkStk_inl, update_mkStk_inl]
        congr 1
        funext k; fin_cases k <;> simp [mkStk]
      have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hstep7 (EvalsToInTime.refl _ _)
      -- Phase 8: encodeChunkRev xRev -> out (out = pairBits x (f y))
      have hp8 := evalsToInTime_embedHostLoop (M := M) (6 : Fin 7) none
        (stmtEncodeChunkRev 1 3 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_encodeChunkRev (fun _ : Unit => stmtEncodeChunkRev 1 3 () none)
          1 3 (by decide) () none rfl x.reverse (false :: false :: f y) (fun _ => []))
      simp only [List.reverse_reverse, List.length_reverse, Option.map_none] at hp8
      have hpair_eq : encodeChunk x ++ false :: false :: f y = pairBits x (f y) := by
        simp [pairBits, List.append_assoc]
      rw [hpair_eq] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hty : h.time.eval y.length ≤ h.time.eval z.length := Turing.poly_eval_mono h.time hy
      have hfy : (f y).length ≤ h.outputPoly.eval z.length :=
        le_trans (h.output_length_le_outputPoly y) (Turing.poly_eval_mono h.outputPoly hy)
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq]
      dsimp only [x, y] at hx hy hty hfy ⊢
      omega }⟩

/-- **Combinator 2 (`raw_bitLoop_fun`):**
If `stepBit : List Bool → Bool` is a raw polynomial-time predicate, then
`fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1`
is a raw polynomial-time function. -/
theorem raw_bitLoop_fun {stepBit : List Bool → Bool} (hStep : IsRawPolyLang stepBit) :
    IsRawPolyFun (fun z => bitLoop stepBit (unpairBits z).2.length (unpairBits z).1) := by
  obtain ⟨h⟩ := hStep
  let M : FinTM2 := h.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  -- Host stacks (Fin 6): 0 = inp/rem, 1 = uRev, 2 = uTmp, 3 = accRev, 4 = scr, 5 = out.
  -- Host labels (Fin 10):
  --   0 = unpair (0 -> 1, goto 1)
  --   1 = loopCheck (pop 0: some -> 2, none -> 8)
  --   2 = copyAccToM (pop 3 -> push 4 and push M.k₀; empty -> 3)
  --   3 = restoreAcc (pop 4 -> push 3; empty -> push false, false to M.k₀, goto 4)
  --   4 = copyUToM (pop 1 -> push 2 and push b, true to M.k₀; empty -> 5)
  --   5 = restoreU (pop 2 -> push 1; empty -> goto .inr M.main)
  --   6 = afterM (pop M.k₁ -> push b to 3, goto 1)
  --   7 = unused? No, 8 labels total (Fin 9): 7 = drainU (1 -> none, goto 8), 8 = revAcc (3 -> 5, halt)
  let tm : FinTM2 :=
    { K := Fin 6 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 5
      Γ := Sum.elim (fun _ : Fin 6 => Bool) M.Γ
      Λ := Fin 9 ⊕ M.Λ
      main := .inl 0
      σ := BoolState × M.σ
      initialState := ((none, none), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr lm => FinTM2.embedStmt (Γ_H := fun _ : Fin 6 => Bool) (fun _ => (6 : Fin 9)) (M.m lm)
        | .inl 0 => embedHostLoop (M := M) 0 (some 1) (stmtUnpair 0 1 () none)
        | .inl 1 =>
            .pop (Sum.inl 0) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 7)))
        | .inl 2 =>
            .pop (Sum.inl 3) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 4) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 2))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
        | .inl 3 =>
            .pop (Sum.inl 4) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 3)))
                (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                  (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun false)
                    (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
        | .inl 4 =>
            .pop (Sum.inl 1) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 2) (fun s => s.1.1.getD false)
                  (.push (Sum.inr M.k₀) (fun s => h.inputAlphabet.invFun (s.1.1.getD false))
                    (.push (Sum.inr M.k₀) (fun _ => h.inputAlphabet.invFun true)
                      (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 4)))))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (Sum.inl 2) (fun s o => ((o, none), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (Sum.inl 1) (fun s => s.1.1.getD false)
                  (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inr M.main)))
        | .inl 6 =>
            .pop (Sum.inr M.k₁) (fun s o => ((o.map h.outputAlphabet, none), s.2))
              (.push (Sum.inl 3) (fun s => s.1.1.getD false)
                (.load (fun s => ((none, none), s.2)) (.goto fun _ => .inl 1)))
        | .inl 7 => embedHostLoop (M := M) 7 (some 8) (stmtDrain 1 () none)
        | .inl 8 => embedHostLoop (M := M) 8 none (stmtRevMove 3 5 () none) }
  let mkH (s0 s1 s2 s3 s4 s5 : List Bool) : Fin 6 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5
  have hcopyAcc : ∀ (xs accM : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] xs accM [])
            (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] [] (xs.reverse ++ accM) [])
            (Function.update (fun _ => []) M.k₀ ((xs.reverse ++ accM).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] [] accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accM rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: xs) accM [])
                (Function.update (fun _ => []) M.k₀ (accM.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 2), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] xs (b :: accM) [])
                (Function.update (fun _ => []) M.k₀ ((b :: accM).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: accM) rem uRev
        have hrev : xs.reverse ++ b :: accM = (b :: xs).reverse ++ accM := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestAcc : ∀ (xs accR mL : List Bool) (rem uRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 3), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] accR xs [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem uRev [] (xs.reverse ++ accR) [] [])
            (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR [] [])
                (Function.update (fun _ => []) M.k₀ ((false :: false :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp
          · simp [mkStk, Function.update_idem, List.map_cons]
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro accR mL rem uRev
        have hstep : tm.step
            ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] accR (b :: xs) [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 3), ((none, none), M.initialState),
              mkStk (mkH rem uRev [] (b :: accR) xs [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: accR) mL rem uRev
        have hrev : xs.reverse ++ b :: accR = (b :: xs).reverse ++ accR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyU : ∀ (xs tmp mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 4), ((none, none), M.initialState),
          mkStk (mkH rem xs tmp accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem [] (xs.reverse ++ tmp) accR [] [])
            (Function.update (fun _ => []) M.k₀ ((encodeChunk xs.reverse ++ mL).map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem [] tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append, show encodeChunk [] = [] from rfl, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro tmp mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem (b :: xs) tmp accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 4), ((none, none), M.initialState),
              mkStk (mkH rem xs (b :: tmp) accR [] [])
                (Function.update (fun _ => []) M.k₀ ((true :: b :: mL).map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl, update_mkStk_inr, update_mkStk_inr]
          congr 1
          · funext k; fin_cases k <;> simp [mkStk]
          · simp [mkStk, Function.update_idem, List.map_cons]
        have hrest := ih (b :: tmp) (true :: b :: mL) rem accR
        have hrev : xs.reverse ++ b :: tmp = (b :: xs).reverse ++ tmp := by simp
        have henc : encodeChunk xs.reverse ++ true :: b :: mL =
            encodeChunk (b :: xs).reverse ++ mL := by
          simp [encodeChunk, List.flatMap_append]
        rw [hrev, henc] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestU : ∀ (xs uR mL : List Bool) (rem accR : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl 5), ((none, none), M.initialState),
          mkStk (mkH rem uR xs accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk (mkH rem (xs.reverse ++ uR) [] accR [] [])
            (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
              mkStk (mkH rem uR [] accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro uR mL rem accR
        have hstep : tm.step
            ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem uR (b :: xs) accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ =
            some ⟨some (Sum.inl 5), ((none, none), M.initialState),
              mkStk (mkH rem (b :: uR) xs accR [] [])
                (Function.update (fun _ => []) M.k₀ (mL.map h.inputAlphabet.invFun))⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkStk_inl]
          congr 1; funext k; fin_cases k <;> simp [mkStk]
        have hrest := ih (b :: uR) mL rem accR
        have hrev : xs.reverse ++ b :: uR = (b :: xs).reverse ++ uR := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  -- One full loop iteration advancing `bitLoop stepBit k u` to `bitLoop stepBit (k + 1) u`:
  have honeIter : ∀ (b : Bool) (rem u : List Bool) (k : ℕ),
      let acc := bitLoop stepBit k u
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] []) (fun _ => [])⟩)
        (2 * k + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + k)) := by
    intro b rem u k acc
    -- Step 1: pop b from rem, go to 2
    have hs1 : tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH (b :: rem) u.reverse [] acc.reverse [] []) (fun _ => [])⟩ =
        some ⟨some (Sum.inl 2), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₀ ([].map h.inputAlphabet.invFun))⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp
      · simp
    have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
    -- Step 2: copyAccToM
    have hp2 := hcopyAcc acc.reverse [] rem u.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
    -- Step 3: restoreAcc + push false, false
    have hp3 := hrestAcc acc [] acc rem u.reverse
    simp only [List.append_nil] at hp3
    -- Step 4: copyUToM
    have hp4 := hcopyU u.reverse [] (false :: false :: acc) rem acc.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
    have hpairEq : encodeChunk u ++ false :: false :: acc = pairBits u acc := by
      simp [pairBits, List.append_assoc]
    rw [hpairEq] at hp4
    -- Step 5: restoreU -> .inr M.main
    have hp5 := hrestU u [] (pairBits u acc) rem acc.reverse
    simp only [List.append_nil] at hp5
    -- Step 6: run M on pairBits u acc
    have hMraw := h.outputsFun (pairBits u acc)
    have hp6 := FinTM2.evalsToInTime_embed (Γ_H := fun _ : Fin 6 => Bool) (M := M)
      (fun _ => (6 : Fin 9)) tm.m (fun _ => rfl) (none, none)
      (mkH rem u.reverse [] acc.reverse [] []) hMraw
    change EvalsToInTime tm.step
      ⟨some (Sum.inr M.main), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (initList M (List.map h.inputAlphabet.invFun (pairBits u acc))).stk⟩
      (some ⟨some (Sum.inl 6), ((none, none), M.initialState),
        mkStk (mkH rem u.reverse [] acc.reverse [] [])
          (haltList M (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)])).stk⟩)
      (h.time.eval (pairBits u acc).length) at hp6
    rw [initList_stk_eq_update, haltList_stk_eq_update] at hp6
    -- Step 7: afterM pops M.k₁ and pushes onto accRev
    have hs7 : tm.step
        ⟨some (Sum.inl 6), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] acc.reverse [] [])
            (Function.update (fun _ => []) M.k₁
              (List.map h.outputAlphabet.invFun [stepBit (pairBits u acc)]))⟩ =
        some ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit (k + 1) u).reverse [] [])
            (fun _ => [])⟩ := by
      change some (TM2.stepAux (tm.m (Sum.inl 6)) _ _) = _
      dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
      simp only [List.map_cons, List.map_nil, Function.update_self, List.head?_cons,
        Option.map_some, Option.getD_some, List.tail_cons]
      congr 1; congr 1
      erw [update_mkStk_inr, update_mkStk_inl]
      congr 1
      · funext j; fin_cases j <;> simp [mkStk, bitLoop, acc]
      · simp [Function.update_idem]
    have hp7 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs7 (EvalsToInTime.refl _ _)
    have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
      (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7
    refine evalsToInTime_mono hchain ?_
    have haccLen : acc.length = k := bitLoop_length stepBit k u
    have hpairLen : (pairBits u acc).length = 2 * u.length + 2 + k := by
      rw [pairBits_length, haccLen]
    simp only [haccLen, hpairLen]
    omega
  -- Inductive loop over `rem` with uniform per-iteration bound `B`:
  have hloop : ∀ (rem u : List Bool) (k N : ℕ),
      k + rem.length ≤ N →
      EvalsToInTime tm.step
        ⟨some (Sum.inl 1), ((none, none), M.initialState),
          mkStk (mkH rem u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 7), ((none, none), M.initialState),
          mkStk (mkH [] u.reverse [] (bitLoop stepBit (k + rem.length) u).reverse [] []) (fun _ => [])⟩)
        (rem.length * (2 * N + 2 * u.length + 6 + h.time.eval (2 * u.length + 2 + N)) + 1) := by
    intro rem
    induction rem with
    | nil =>
        intro u k N _
        have hs : tm.step
            ⟨some (Sum.inl 1), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl 7), ((none, none), M.initialState),
              mkStk (mkH [] u.reverse [] (bitLoop stepBit k u).reverse [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH, Sum.elim]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkStk_inl]
          congr 1; funext j; fin_cases j <;> simp
        rw [List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rem ih =>
        intro u k N hle
        have hstep := honeIter b rem u k
        have hrest := ih u (k + 1) N (by simp at hle; omega)
        have hchain := evalsTrans hstep hrest
        have hkEq : k + 1 + rem.length = k + (b :: rem).length := by simp; omega
        rw [hkEq] at hchain
        refine evalsToInTime_mono hchain ?_
        have hkLe : k ≤ N := by simp at hle; omega
        have htm : h.time.eval (2 * u.length + 2 + k) ≤ h.time.eval (2 * u.length + 2 + N) :=
          Turing.poly_eval_mono h.time (by omega)
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
  let timeSub : Polynomial ℕ := h.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
  let T : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + timeSub) +
      Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      let u := (unpairBits z).1
      let rem := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (Sum.inl 0), ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 1 []) 0 z) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitLoop stepBit rem.length u)) =
          ⟨none, ((none, none), M.initialState),
            mkStk (Function.update (Function.update (fun _ => []) 5 (bitLoop stepBit rem.length u)) 3 [])
              (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk]; try rfl)
        | inr k => simp [tm, mkStk]
      -- Phase 1: unpair z -> uRev = u.reverse, inp = rem
      have hp1 := evalsToInTime_embedHostLoop (M := M) (0 : Fin 9) (some 1)
        (stmtUnpair 0 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_unpair (fun _ : Unit => stmtUnpair 0 1 () none) 0 1 (by decide) () none rfl
          z [] (fun _ => []))
      simp only [List.append_nil, Option.map_some] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 1 u.reverse) 0 rem =
          mkH rem u.reverse [] (bitLoop stepBit 0 u).reverse [] [] := by
        funext k; fin_cases k <;> simp [mkH, bitLoop]
      rw [hm1] at hp1
      -- Phase 2: run loop
      have hp2 := hloop rem u 0 rem.length (by omega)
      simp only [Nat.zero_add] at hp2
      have hm2 : mkH [] u.reverse [] (bitLoop stepBit rem.length u).reverse [] [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 u.reverse := by
        funext k; fin_cases k <;> simp [mkH]
      rw [hm2] at hp2
      -- Phase 3: drain uRev
      have hp3 := evalsToInTime_embedHostLoop (M := M) (7 : Fin 9) (some 8)
        (stmtDrain 1 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_drain (fun _ : Unit => stmtDrain 1 () none) 1 () none rfl
          u.reverse (Function.update (fun _ => []) 3 (bitLoop stepBit rem.length u).reverse))
      simp only [List.length_reverse, Option.map_some] at hp3
      have hm3 : Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 3
            (bitLoop stepBit rem.length u).reverse) 1 [] =
          Function.update (Function.update (fun _ : Fin 6 => ([] : List Bool)) 5 []) 3
            (bitLoop stepBit rem.length u).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      -- Phase 4: revMove accRev -> out
      have hp4 := evalsToInTime_embedHostLoop (M := M) (8 : Fin 9) none
        (stmtRevMove 3 5 () none) tm.m rfl M.initialState (fun _ => [])
        (evalsToInTime_revMove (fun _ : Unit => stmtRevMove 3 5 () none) 3 5 (by decide) () none rfl
          (bitLoop stepBit rem.length u).reverse [] (fun _ => []))
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Option.map_none] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hu : u.length ≤ z.length := unpairBits_fst_length_le z
      have hrem : rem.length ≤ z.length := unpairBits_snd_length_le z
      have hbl : (bitLoop stepBit rem.length u).length = rem.length :=
        bitLoop_length stepBit rem.length u
      have htSub : h.time.eval (2 * u.length + 2 + rem.length) ≤ timeSub.eval z.length := by
        dsimp only [timeSub]
        rw [Polynomial.eval_comp]
        have hlin : (Polynomial.C 3 * Polynomial.X + Polynomial.C 2).eval z.length =
            3 * z.length + 2 := by
          simp [Polynomial.eval_add, Polynomial.eval_mul]
        rw [hlin]
        exact Turing.poly_eval_mono h.time (by omega)
      have hmul : rem.length * (2 * rem.length + 2 * u.length + 6 +
            h.time.eval (2 * u.length + 2 + rem.length)) ≤
          z.length * (4 * z.length + 6 + timeSub.eval z.length) := by
        refine Nat.mul_le_mul hrem ?_
        omega
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hbl]
      dsimp only [u, rem] at hu hrem hmul ⊢
      omega }⟩

end SubroutineCombinators

/-!
## Section 4: Leaf `FinTM2` Primitives and Cartesian Tuple Calculus
-/

section LeafPrimitives

theorem isRawPolyFun_id : IsRawPolyFun id :=
  ⟨Turing.idComputableInPolyTime (id : List Bool → List Bool)⟩

theorem isRawPolyFun_comp {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) : IsRawPolyFun (f ∘ g) := by
  obtain ⟨mf⟩ := hf; obtain ⟨mg⟩ := hg
  exact TM2ComputableInPolyTime.comp mg mf

theorem isRawPolyLang_comp {L : List Bool → Bool} {f : List Bool → List Bool}
    (hL : IsRawPolyLang L) (hf : IsRawPolyFun f) : IsRawPolyLang (L ∘ f) := by
  obtain ⟨mL⟩ := hL; obtain ⟨mf⟩ := hf
  exact TM2ComputableInPolyTime.comp mf mL

theorem isRawPolyLang_to_fun {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyFun (fun x => [L x]) := by
  obtain ⟨m⟩ := hL
  exact ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := m.outputsFun }⟩

theorem isRawPolyLang_not {L : List Bool → Bool} (hL : IsRawPolyLang L) :
    IsRawPolyLang (complLang L) := by
  rw [← isPolyTime_iff_isRawPolyLang] at hL ⊢
  exact isPolyTime_comp hL isPolyTime_not

/-- Constant Boolean language `fun _ => b` is raw polynomial-time. -/
theorem isRawPolyLang_const (b : Bool) : IsRawPolyLang (fun _ => b) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtDrain () 0 (some 1)
        | 1 => .push () (fun _ => b) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨some 0, (none, none), Function.update (fun _ => []) () x⟩ := by
        unfold initList; congr 1; funext k; cases k; simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [b]) =
          ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := rfl
      have hp1 := evalsToInTime_drain tm.m () 0 (some 1) rfl x (fun _ => [])
      have hs2 : tm.step ⟨some 1, (none, none), Function.update (fun _ => []) () []⟩ =
          some ⟨none, (none, none), Function.update (fun _ => []) () [b]⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self, Function.update_idem]
        rfl
      have hp2 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs2 (EvalsToInTime.refl _ _)
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp [Polynomial.eval_add] }⟩

/-- Constant bitstring function `fun _ => c` is raw polynomial-time. -/
theorem isRawPolyFun_const (c : List Bool) : IsRawPolyFun (fun _ => c) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit ⊕ Fin (c.length + 1)
      main := .inl ()
      σ := BoolState
      initialState := (none, none)
      m := fun
        | .inl () => stmtDrain () (.inl ()) (some (.inr ⟨c.length, Nat.lt_succ_self _⟩))
        | .inr i =>
            if hi : i.1 = 0 then .halt
            else .push () (fun _ => c.getD (i.1 - 1) false)
              (.goto fun _ => .inr ⟨i.1 - 1, by omega⟩) }
  have hemit : ∀ (k : ℕ) (hk : k ≤ c.length) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inr ⟨k, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩
        (some ⟨none, (none, none), Function.update (fun _ => []) () (c.take k ++ acc)⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro hk acc
        have hs : tm.step
            ⟨some (Sum.inr ⟨0, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩ =
            some ⟨none, (none, none), Function.update (fun _ => []) () acc⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inr ⟨0, by omega⟩)) _ _) = _
          simp [tm, TM2.stepAux]
          rfl
        rw [List.take_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro hk acc
        have hs : tm.step
            ⟨some (Sum.inr ⟨k + 1, by omega⟩), (none, none), Function.update (fun _ => []) () acc⟩ =
            some ⟨some (Sum.inr ⟨k, by omega⟩), (none, none),
              Function.update (fun _ => []) () (c.getD k false :: acc)⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inr ⟨k + 1, by omega⟩)) _ _) = _
          simp [tm, TM2.stepAux]
          rfl
        have hrest := ih (by omega) (c.getD k false :: acc)
        have htake : c.take k ++ c.getD k false :: acc = c.take (k + 1) ++ acc := by
          have hklt : k < c.length := by omega
          rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
            List.append_assoc, List.singleton_append]
        rw [htake] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C (c.length + 2)
    outputsFun := fun x => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨some (Sum.inl ()), (none, none), Function.update (fun _ => []) () x⟩ := by
        unfold initList; congr 1; funext k; cases k; simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun c) =
          ⟨none, (none, none), Function.update (fun _ => []) () c⟩ := by
        unfold haltList; congr 1; funext k; cases k; simp [tm]
      have hp1 := evalsToInTime_drain tm.m () (Sum.inl ()) (some (Sum.inr ⟨c.length, Nat.lt_succ_self _⟩))
        rfl x (fun _ => [])
      have hp2 := hemit c.length le_rfl []
      simp only [List.take_length, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
      omega }⟩

/-- First projection of `unpairBits` is raw polynomial-time. -/
theorem isRawPolyFun_fst_unpair : IsRawPolyFun (fun z => (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 0 1 (some 2)
        | 2 => stmtRevMove 1 2 2 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun x) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 x) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := evalsToInTime_drain tm.m 0 1 (some 2) rfl y (Function.update (fun _ => []) 1 x.reverse)
      have hm2 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 x.reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 2 (by decide) 2 none rfl x.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hchain := evalsTrans (evalsTrans hp1 hp2) hp3
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Second projection of `unpairBits` is raw polynomial-time. -/
theorem isRawPolyFun_snd_unpair : IsRawPolyFun (fun z => (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtDrain 1 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun y) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 y) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_drain tm.m 1 1 none rfl x.reverse (Function.update (fun _ => []) 0 y)
      simp only [List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

/-- Diagonal pairing `fun z => pairBits z z` is raw polynomial-time. -/
theorem isRawPolyFun_dup : IsRawPolyFun (fun z => pairBits z z) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtCopyRev 0 1 2 0 (some 1)
        | 1 => stmtRevMove 2 3 1 (some 2)
        | 2 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 3))
        | 3 => stmtEncodeChunkRev 1 3 3 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none),
            Function.update (Function.update (Function.update (fun _ => []) 2 []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits z z)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 (pairBits z z)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_copyRev tm.m 0 1 2 (by decide) (by decide) (by decide) 0 (some 1) rfl
        z [] [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 z.reverse) 1 z.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 []) 2 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 2 3 (by decide) 1 (some 2) rfl z.reverse []
        (Function.update (fun _ => []) 1 z.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 z.reverse) 3 z) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 z) 1 z.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hs3 : tm.step
          ⟨some 2, (none, none),
            Function.update (Function.update (fun _ => []) 3 z) 1 z.reverse⟩ =
          some ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: z)) 1 z.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp3 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs3 (EvalsToInTime.refl _ _)
      have hp4 := evalsToInTime_encodeChunkRev tm.m 1 3 (by decide) 3 none rfl z.reverse
        (false :: false :: z) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp4
      have hpair : encodeChunk z ++ false :: false :: z = pairBits z z := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- Swapping `pairBits` components is raw polynomial-time. -/
theorem isRawPolyFun_swap : IsRawPolyFun (fun z => pairBits (unpairBits z).2 (unpairBits z).1) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 0 2 1 (some 2)
        | 2 => stmtRevMove 1 3 2 (some 3)
        | 3 => .push 3 (fun _ => false) (.push 3 (fun _ => false) (.goto fun _ => 4))
        | 4 => stmtEncodeChunkRev 2 3 4 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits y x)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 3 (pairBits y x)) 2 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 []) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 0 2 (by decide) 1 (some 2) rfl y []
        (Function.update (fun _ => []) 1 x.reverse)
      simp only [List.append_nil] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            1 x.reverse) 2 y.reverse) 0 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_revMove tm.m 1 3 (by decide) 2 (some 3) rfl x.reverse []
        (Function.update (fun _ => []) 2 y.reverse)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            2 y.reverse) 3 x) 1 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 x) 2 y.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hs4 : tm.step
          ⟨some 3, (none, none),
            Function.update (Function.update (fun _ => []) 3 x) 2 y.reverse⟩ =
          some ⟨some 4, (none, none),
            Function.update (Function.update (fun _ => []) 3 (false :: false :: x)) 2 y.reverse⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        congr 1; congr 1
        funext k; fin_cases k <;> simp
      have hp4 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs4 (EvalsToInTime.refl _ _)
      have hp5 := evalsToInTime_encodeChunkRev tm.m 2 3 (by decide) 4 none rfl y.reverse
        (false :: false :: x) (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp5
      have hpair : encodeChunk y ++ false :: false :: x = pairBits y x := by
        simp [pairBits, List.append_assoc]
      rw [hpair] at hp5
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- **Cartesian pairing combinator:** `pairBits (f z) (g z)` is raw polynomial-time whenever `f, g` are. -/
theorem isRawPolyFun_pair {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => pairBits (f z) (g z)) := by
  have h1 : IsRawPolyFun ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
      (fun z => pairBits z z)) :=
    isRawPolyFun_comp (raw_onSnd_fun hg) isRawPolyFun_dup
  have h2 := isRawPolyFun_comp isRawPolyFun_swap h1
  have h3 := isRawPolyFun_comp (raw_onSnd_fun hf) h2
  have h4 := isRawPolyFun_comp isRawPolyFun_swap h3
  have hEq :
      ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
        ((fun p => pairBits (unpairBits p).1 (f (unpairBits p).2)) ∘
          ((fun p => pairBits (unpairBits p).2 (unpairBits p).1) ∘
            ((fun p => pairBits (unpairBits p).1 (g (unpairBits p).2)) ∘
              (fun z => pairBits z z))))) =
      fun z => pairBits (f z) (g z) := by
    funext z; simp
  rwa [hEq] at h4

/-- Unpairing and appending `(unpairBits z).1 ++ (unpairBits z).2` is raw polynomial-time. -/
theorem isRawPolyFun_append_unpair : IsRawPolyFun (fun z => (unpairBits z).1 ++ (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 0 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (x ++ y)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 0 (x ++ y)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (fun _ : Fin 2 => ([] : List Bool)) 0 y) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 0 (by decide) 1 none rfl x.reverse y (fun _ => [])
      simp only [List.reverse_reverse, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x] at hx ⊢
      omega }⟩

theorem isRawPolyFun_append {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => f z ++ g z) := by
  have h := isRawPolyFun_comp isRawPolyFun_append_unpair (isRawPolyFun_pair hf hg)
  have hEq : ((fun z => (unpairBits z).1 ++ (unpairBits z).2) ∘ (fun z => pairBits (f z) (g z))) =
      fun z => f z ++ g z := by
    funext z; simp
  rwa [hEq] at h

/-- Extracting the first bit `z.getD 0 false` is a raw polynomial-time predicate. -/
theorem isRawPolyLang_head_bit : IsRawPolyLang (fun z => z.getD 0 false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.push 1 (fun v => v.1.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtDrain 0 1 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (fun _ => []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [z.getD 0 false]) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 [z.getD 0 false]) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hs1 : tm.step ⟨some 0, (none, none), Function.update (fun _ => []) 0 z⟩ =
          some ⟨some 1, (none, none),
            Function.update (Function.update (fun _ => []) 1 [z.getD 0 false]) 0 z.tail⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self]
        cases z with
        | nil =>
            congr 1; congr 1; funext k; fin_cases k <;> simp
        | cons b zs =>
            congr 1; congr 1; funext k; fin_cases k <;> simp
      have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
      have hp2 := evalsToInTime_drain tm.m 0 1 none rfl z.tail
        (Function.update (fun _ => []) 1 [z.getD 0 false])
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      simp only [List.length_tail, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- Conjunction of the head bits of a `pairBits` pair is raw polynomial-time. -/
theorem isRawPolyLang_and_unpair :
    IsRawPolyLang (fun z => (unpairBits z).1.getD 0 false && (unpairBits z).2.getD 0 false) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o1 => (o1, none))
              (.pop 0 (fun v o2 => (v.1, o2))
                (.push 3 (fun v => v.1.getD false && v.2.getD false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 => stmtDrain 2 3 (some 4)
        | 4 => stmtDrain 0 4 none }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [x.getD 0 false && y.getD 0 false]) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false]) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            0 y) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 y)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hs3 : tm.step
          ⟨some 2, (none, none),
            Function.update (Function.update (Function.update (fun _ => []) 0 y) 2 x) 1 []⟩ =
          some ⟨some 3, (none, none),
            Function.update (Function.update (Function.update (fun _ => [])
              3 [x.getD 0 false && y.getD 0 false]) 0 y.tail) 2 x.tail⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux]
        have hgx : x.head?.getD false = x.getD 0 false := by cases x <;> rfl
        have hgy : y.head?.getD false = y.getD 0 false := by cases y <;> rfl
        congr 1; congr 1
        funext k; fin_cases k <;> simp [hgx, hgy]
      have hp3 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs3 (EvalsToInTime.refl _ _)
      have hp4 := evalsToInTime_drain tm.m 2 3 (some 4) rfl x.tail
        (Function.update (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false]) 0 y.tail)
      have hm4 : Function.update (Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            3 [x.getD 0 false && y.getD 0 false]) 0 y.tail) 2 [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool))
            3 [x.getD 0 false && y.getD 0 false]) 0 y.tail := by
        funext k; fin_cases k <;> simp
      rw [hm4] at hp4
      have hp5 := evalsToInTime_drain tm.m 0 4 none rfl y.tail
        (Function.update (fun _ => []) 3 [x.getD 0 false && y.getD 0 false])
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [List.length_tail, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

theorem isRawPolyLang_and {L₁ L₂ : List Bool → Bool}
    (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => L₁ x && L₂ x) := by
  have h := isRawPolyLang_comp isRawPolyLang_and_unpair
    (isRawPolyFun_pair (isRawPolyLang_to_fun h₁) (isRawPolyLang_to_fun h₂))
  have hEq : ((fun z => (unpairBits z).1.getD 0 false && (unpairBits z).2.getD 0 false) ∘
      (fun x => pairBits [L₁ x] [L₂ x])) = fun x => L₁ x && L₂ x := by
    funext x; simp
  rwa [hEq] at h

/-- Unary length function `fun z => List.replicate z.length false` is raw polynomial-time. -/
theorem isRawPolyFun_toUnaryLen : IsRawPolyFun (fun z => List.replicate z.length false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := BoolState
      initialState := (none, none)
      m := fun _ =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.push 1 (fun _ => false) (.load (fun _ => (none, none)) (.goto fun _ => ())))
            (.load (fun _ => (none, none)) .halt)) }
  have hloop : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩
        (some ⟨none, (none, none),
          Function.update (Function.update (fun _ => []) 1 (List.replicate xs.length false ++ acc)) 0 []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨none, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 (b :: xs)⟩ =
            some ⟨some (), (none, none),
              Function.update (Function.update (fun _ => []) 1 (false :: acc)) 0 xs⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: acc)
        have hrep : List.replicate xs.length false ++ false :: acc =
            List.replicate (b :: xs).length false ++ acc := by
          simp [List.replicate_succ']
        rw [hrep] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate z.length false)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 (List.replicate z.length false)) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp := hloop z []
      simp only [List.append_nil] at hp
      rw [← hinit, ← hhalt] at hp
      refine evalsToInTime_mono hp ?_
      simp [Polynomial.eval_add] }⟩

/-- `List.tail` is raw polynomial-time (1 step!). -/
theorem isRawPolyFun_tail : IsRawPolyFun (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Unit
      initialState := ()
      m := fun _ => .pop () (fun _ _ => ()) .halt }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun z =>
      { steps := 1
        evals_in_steps := by
          cases z <;> rfl
        steps_le_m := by simp } }⟩

/-- Counting `true` bits in unary `fun z => List.replicate (z.count true) false` is raw polynomial-time. -/
theorem isRawPolyFun_countTrue : IsRawPolyFun (fun z => List.replicate (z.count true) false) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := BoolState
      initialState := (none, none)
      m := fun _ =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1 == some true)
            (.push 1 (fun _ => false) (.load (fun _ => (none, none)) (.goto fun _ => ())))
            (.branch (fun v => v.1 == some false)
              (.load (fun _ => (none, none)) (.goto fun _ => ()))
              (.load (fun _ => (none, none)) .halt))) }
  have hloop : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩
        (some ⟨none, (none, none),
          Function.update (Function.update (fun _ => []) 1
            (List.replicate (xs.count true) false ++ acc)) 0 []⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hs : tm.step
            ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨none, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, List.tail_nil, Function.update_idem]
          simp only [show ((none : Option Bool) == some true) = false from rfl,
            show ((none : Option Bool) == some false) = false from rfl, cond_false]
          rfl
        rw [List.count_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        cases b with
        | false =>
            have hs : tm.step
                ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (false :: xs)⟩ =
                some ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 xs⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.tail_cons, Function.update_idem]
              simp only [show ((some false : Option Bool) == some true) = false from rfl,
                show ((some false : Option Bool) == some false) = true from rfl, cond_true, cond_false]
              rfl
            have hrest := ih acc
            have hc : (false :: xs).count true = xs.count true := by simp
            rw [hc]
            exact evalsToInTime_step hs hrest
        | true =>
            have hs : tm.step
                ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (true :: xs)⟩ =
                some ⟨some (), (none, none),
                  Function.update (Function.update (fun _ => []) 1 (false :: acc)) 0 xs⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Function.update_idem]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih (false :: acc)
            have hc : List.replicate (xs.count true) false ++ false :: acc =
                List.replicate ((true :: xs).count true) false ++ acc := by
              simp [List.replicate_succ']
            rw [hc] at hrest
            exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some (), (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate (z.count true) false)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 1 (List.replicate (z.count true) false)) 0 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp := hloop z []
      simp only [List.append_nil] at hp
      rw [← hinit, ← hhalt] at hp
      refine evalsToInTime_mono hp ?_
      simp [Polynomial.eval_add] }⟩

/-- Comparing lengths `(unpairBits z).1.length ≤ (unpairBits z).2.length` is raw polynomial-time. -/
theorem isRawPolyLang_unaryLe :
    IsRawPolyLang (fun z => decide ((unpairBits z).1.length ≤ (unpairBits z).2.length)) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.load (fun _ => (none, none)) (.goto fun _ => 1))
                    (.push 2 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 2)))))
                (.push 2 (fun _ => true)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 2 => stmtDrain 1 2 none
        | 3 => stmtDrain 0 3 none }
  have hcmp : ∀ (a b : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 a) 0 b⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 2 [decide (a.length ≤ b.length)]⟩)
        (a.length + b.length + 2) := by
    intro a
    induction a with
    | nil =>
        intro b
        have hs : tm.step
            ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 b⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update (fun _ => []) 2 [true]) 0 b⟩ := by
          simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 3 none rfl b (Function.update (fun _ => []) 2 [true])
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [true]) 0 [] =
            Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [decide (([] : List Bool).length ≤ b.length)] := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons x xs ih =>
        intro b
        cases b with
        | nil =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (x :: xs)) 0 []⟩ =
                some ⟨some 2, (none, none),
                  Function.update (Function.update (fun _ => []) 2 [false]) 1 xs⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
            have hp2 := evalsToInTime_drain tm.m 1 2 none rfl xs (Function.update (fun _ => []) 2 [false])
            have hch := evalsTrans hp1 hp2
            have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 [false]) 1 [] =
                Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
                  [decide ((x :: xs).length ≤ ([] : List Bool).length)] := by
              funext k; fin_cases k <;> simp
            rw [hm] at hch
            refine evalsToInTime_mono hch ?_
            simp; omega
        | cons y ys =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (x :: xs)) 0 (y :: ys)⟩ =
                some ⟨some 1, (none, none),
                  Function.update (Function.update (fun _ => []) 1 xs) 0 ys⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih ys
            have hd : decide (xs.length ≤ ys.length) = decide ((x :: xs).length ≤ (y :: ys).length) := by
              simp
            rw [hd] at hrest
            refine evalsToInTime_mono (evalsToInTime_step hs hrest) ?_
            simp; omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun [decide (x.length ≤ y.length)]) =
          ⟨none, (none, none), Function.update (fun _ => []) 2 [decide (x.length ≤ y.length)]⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := hcmp x.reverse y
      simp only [List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Unary minimum `List.replicate (min (unpairBits z).1.length (unpairBits z).2.length) false`. -/
theorem isRawPolyFun_unaryMin :
    IsRawPolyFun (fun z => List.replicate (min (unpairBits z).1.length (unpairBits z).2.length) false) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.push 2 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 2 => stmtDrain 1 2 none
        | 3 => stmtDrain 0 3 none }
  have hmin : ∀ (a b acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none),
          Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 a) 0 b⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 2 (List.replicate (min a.length b.length) false ++ acc)⟩)
        (a.length + b.length + 2) := by
    intro a
    induction a with
    | nil =>
        intro b acc
        have hs : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 []) 0 b⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update (fun _ => []) 2 acc) 0 b⟩ := by
          simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 3 none rfl b (Function.update (fun _ => []) 2 acc)
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 acc) 0 [] =
            Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
              (List.replicate (min ([] : List Bool).length b.length) false ++ acc) := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons x xs ih =>
        intro b acc
        cases b with
        | nil =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 (x :: xs)) 0 []⟩ =
                some ⟨some 2, (none, none),
                  Function.update (Function.update (fun _ => []) 2 acc) 1 xs⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
            have hp2 := evalsToInTime_drain tm.m 1 2 none rfl xs (Function.update (fun _ => []) 2 acc)
            have hch := evalsTrans hp1 hp2
            have hm : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 acc) 1 [] =
                Function.update (fun _ : Fin 3 => ([] : List Bool)) 2
                  (List.replicate (min (x :: xs).length ([] : List Bool).length) false ++ acc) := by
              funext k; fin_cases k <;> simp
            rw [hm] at hch
            refine evalsToInTime_mono hch ?_
            simp; omega
        | cons y ys =>
            have hs : tm.step
                ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 acc) 1 (x :: xs)) 0 (y :: ys)⟩ =
                some ⟨some 1, (none, none),
                  Function.update (Function.update (Function.update (fun _ => []) 2 (false :: acc)) 1 xs) 0 ys⟩ := by
              simp [FinTM2.step, TM2.step, tm, TM2.stepAux]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih ys (false :: acc)
            have hrep : List.replicate (min xs.length ys.length) false ++ false :: acc =
                List.replicate (min (x :: xs).length (y :: ys).length) false ++ acc := by
              simp [Nat.succ_min_succ, List.replicate_succ']
            rw [hrep] at hrest
            refine evalsToInTime_mono (evalsToInTime_step hs hrest) ?_
            simp; omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (List.replicate (min x.length y.length) false)) =
          ⟨none, (none, none),
            Function.update (fun _ => []) 2 (List.replicate (min x.length y.length) false)⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 x.reverse) 0 y =
          Function.update (Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool))
            2 []) 1 x.reverse) 0 y := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := hmin x.reverse y []
      simp only [List.length_reverse, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy ⊢
      omega }⟩

/-- Unary multiplication `List.replicate ((unpairBits z).1.length * (unpairBits z).2.length) false`. -/
theorem isRawPolyFun_unaryMul :
    IsRawPolyFun (fun z => List.replicate ((unpairBits z).1.length * (unpairBits z).2.length) false) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 1 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => 2))
                (.load (fun _ => (none, none)) (.goto fun _ => 4)))
        | 2 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 2 (fun _ => false)
                  (.push 3 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 3 => stmtRevMove 2 0 3 (some 1)
        | 4 => stmtDrain 0 4 none }
  let mkM (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have hinner : ∀ (ys scr out xs : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), mkM ys xs scr out⟩
        (some ⟨some 3, (none, none),
          mkM [] xs (List.replicate ys.length false ++ scr) (List.replicate ys.length false ++ out)⟩)
        (ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro scr out xs
        have hs : tm.step ⟨some 2, (none, none), mkM [] xs scr out⟩ =
            some ⟨some 3, (none, none), mkM [] xs scr out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro scr out xs
        have hs : tm.step ⟨some 2, (none, none), mkM (b :: ys) xs scr out⟩ =
            some ⟨some 2, (none, none), mkM ys xs (false :: scr) (false :: out)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: scr) (false :: out) xs
        have hr1 : List.replicate ys.length false ++ false :: scr =
            List.replicate (b :: ys).length false ++ scr := by simp [List.replicate_succ']
        have hr2 : List.replicate ys.length false ++ false :: out =
            List.replicate (b :: ys).length false ++ out := by simp [List.replicate_succ']
        rw [hr1, hr2] at hrest
        exact evalsToInTime_step hs hrest
  have houter : ∀ (xs ys out : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), mkM ys xs [] out⟩
        (some ⟨none, (none, none),
          Function.update (fun _ => []) 3 (List.replicate (xs.length * ys.length) false ++ out)⟩)
        (xs.length * (2 * ys.length + 3) + ys.length + 2) := by
    intro xs
    induction xs with
    | nil =>
        intro ys out
        have hs : tm.step ⟨some 1, (none, none), mkM ys [] [] out⟩ =
            some ⟨some 4, (none, none), Function.update (Function.update (fun _ => []) 3 out) 0 ys⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs (EvalsToInTime.refl _ _)
        have hp2 := evalsToInTime_drain tm.m 0 4 none rfl ys (Function.update (fun _ => []) 3 out)
        have hch := evalsTrans hp1 hp2
        have hm : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 out) 0 [] =
            Function.update (fun _ : Fin 4 => ([] : List Bool)) 3
              (List.replicate (([] : List Bool).length * ys.length) false ++ out) := by
          funext k; fin_cases k <;> simp
        rw [hm] at hch
        refine evalsToInTime_mono hch ?_
        simp; omega
    | cons a xs ih =>
        intro ys out
        have hs1 : tm.step ⟨some 1, (none, none), mkM ys (a :: xs) [] out⟩ =
            some ⟨some 2, (none, none), mkM ys xs [] out⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkM, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hp1 : EvalsToInTime tm.step _ _ 1 := evalsToInTime_step hs1 (EvalsToInTime.refl _ _)
        have hp2 := hinner ys [] out xs
        simp only [List.append_nil] at hp2
        have hm2 : mkM [] xs (List.replicate ys.length false) (List.replicate ys.length false ++ out) =
            Function.update (Function.update (mkM [] xs [] (List.replicate ys.length false ++ out)) 0 [])
              2 (List.replicate ys.length false) := by
          funext k; fin_cases k <;> simp [mkM]
        rw [hm2] at hp2
        have hp3 := evalsToInTime_revMove tm.m 2 0 (by decide) 3 (some 1) rfl
          (List.replicate ys.length false) [] (mkM [] xs [] (List.replicate ys.length false ++ out))
        simp only [List.reverse_replicate, List.append_nil, List.length_replicate] at hp3
        have hm3 : Function.update (Function.update
              (mkM [] xs [] (List.replicate ys.length false ++ out)) 0 (List.replicate ys.length false)) 2 [] =
            mkM (List.replicate ys.length false) xs [] (List.replicate ys.length false ++ out) := by
          funext k; fin_cases k <;> simp [mkM]
        rw [hm3] at hp3
        have hp4 := ih (List.replicate ys.length false) (List.replicate ys.length false ++ out)
        simp only [List.length_replicate] at hp4
        have hmul : List.replicate (xs.length * ys.length) false ++
              (List.replicate ys.length false ++ out) =
            List.replicate ((a :: xs).length * ys.length) false ++ out := by
          rw [← List.append_assoc, ← List.replicate_add]
          simp [Nat.succ_mul]
        rw [hmul] at hp4
        have hch := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
        refine evalsToInTime_mono hch ?_
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun z => by
      let x := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (List.replicate (x.length * y.length) false)) =
          ⟨none, (none, none),
            Function.update (fun _ => []) 3 (List.replicate (x.length * y.length) false)⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 x.reverse) 0 y =
          mkM y x.reverse [] [] := by
        funext k; fin_cases k <;> simp [mkM]
      rw [hm1] at hp1
      have hp2 := houter x.reverse y []
      simp only [List.length_reverse, List.append_nil] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hxy : x.length * (2 * y.length + 3) ≤ z.length * (2 * z.length + 3) :=
        Nat.mul_le_mul hx (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [x, y] at hx hy hxy ⊢
      nlinarith }⟩

/-- `decodeZ` is raw polynomial-time. -/
theorem isRawPolyFun_decodeZ : IsRawPolyFun decodeZ := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o1 => (o1, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun v o2 => (v.1, o2))
                  (.branch (fun v => v.2.isSome)
                    (.branch (fun v => v.1 == some true)
                      (.push 1 (fun v => v.2.getD false)
                        (.load (fun _ => (none, none)) (.goto fun _ => 0)))
                      (.load (fun _ => (none, none)) (.goto fun _ => 0)))
                    (.load (fun _ => (none, none)) (.goto fun _ => 1))))
                (.load (fun _ => (none, none)) (.goto fun _ => 1)))
        | 1 => stmtRevMove 1 2 1 none }
  have hdecN : ∀ (n : ℕ) (bs : List Bool), bs.length ≤ n → ∀ (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 bs⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update (fun _ => []) 1 ((decodeZ bs).reverse ++ acc)) 0 []⟩)
        (bs.length + 1) := by
    intro n
    induction n with
    | zero =>
        intro bs hlen acc
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hbs
        have hs : tm.step
            ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
            some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [show decodeZ [] = [] from rfl, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro bs hlen acc
        match bs with
        | [] =>
            have hs : tm.step
                ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ =
                some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
              rfl
            rw [show decodeZ [] = [] from rfl, List.reverse_nil, List.nil_append]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
        | [b] =>
            have hs : tm.step
                ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 [b]⟩ =
                some ⟨some 1, (none, none), Function.update (Function.update (fun _ => []) 1 acc) 0 []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, List.head?_nil, Option.isSome_some, Option.isSome_none,
                cond_true, cond_false, List.tail_cons, List.tail_nil, Function.update_idem]
              rfl
            rw [show decodeZ [b] = [] from by cases b <;> rfl, List.reverse_nil, List.nil_append]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | true :: b :: rest =>
            have hs : tm.step
                ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (true :: b :: rest)⟩ =
                some ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 (b :: acc)) 0 rest⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, Option.isSome_some, beq_self_eq_true, Option.getD_some,
                cond_true, List.tail_cons, Function.update_idem]
              congr 1; congr 1; funext k; fin_cases k <;> simp
            have hrest := ih rest (by simp only [List.length_cons] at hlen; omega) (b :: acc)
            have hrev : (decodeZ rest).reverse ++ b :: acc = (decodeZ (true :: b :: rest)).reverse ++ acc := by
              simp [decodeZ]
            rw [hrev] at hrest
            exact evalsToInTime_mono (evalsToInTime_step hs hrest) (by simp)
        | false :: b :: rest =>
            have hs : tm.step
                ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 (false :: b :: rest)⟩ =
                some ⟨some 0, (none, none),
                  Function.update (Function.update (fun _ => []) 1 acc) 0 rest⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
                List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Function.update_idem]
              simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
              rfl
            have hrest := ih rest (by simp only [List.length_cons] at hlen; omega) acc
            have hrev : decodeZ (false :: b :: rest) = decodeZ rest := rfl
            rw [hrev]
            exact evalsToInTime_mono (evalsToInTime_step hs hrest) (by simp)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun bs => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun bs) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 bs⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (decodeZ bs)) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 2 (decodeZ bs)) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hdecN bs.length bs le_rfl []
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 (decodeZ bs).reverse) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1 (decodeZ bs).reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 none rfl (decodeZ bs).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hchain := evalsTrans hp1 hp2
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hdl := decodeZ_length_le bs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega }⟩

/-- `fun z => encodeZ (unpairBits z).1.length (unpairBits z).2` is raw polynomial-time. -/
theorem isRawPolyFun_encodeZ :
    IsRawPolyFun (fun z => encodeZ (unpairBits z).1.length (unpairBits z).2) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 1 (fun v _ => v)
                  (.push 2 (fun _ => true)
                    (.push 2 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 2 (fun _ => false)
                  (.push 2 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 2))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 3 => stmtRevMove 2 3 3 none }
  let mkE (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have henc : ∀ (y bL acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none), mkE y bL acc []⟩
        (some ⟨some 2, (none, none), mkE [] (bL.drop y.length) ((encodeChunk y).reverse ++ acc) []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro bL acc
        have hs : tm.step ⟨some 1, (none, none), mkE [] bL acc []⟩ =
            some ⟨some 2, (none, none), mkE [] bL acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero, show encodeChunk [] = [] from rfl, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro bL acc
        have hs : tm.step ⟨some 1, (none, none), mkE (b :: y) bL acc []⟩ =
            some ⟨some 1, (none, none), mkE y bL.tail (b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_cons,
            Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih bL.tail (b :: true :: acc)
        have hdrop : bL.tail.drop y.length = bL.drop (b :: y).length := by
          cases bL <;> simp
        have hrev : (encodeChunk y).reverse ++ b :: true :: acc =
            (encodeChunk (b :: y)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [hdrop, hrev] at hrest
        exact evalsToInTime_step hs hrest
  have hpad : ∀ (bL acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), mkE [] bL acc []⟩
        (some ⟨some 3, (none, none),
          mkE [] [] (List.replicate (2 * bL.length) false ++ acc) []⟩)
        (bL.length + 1) := by
    intro bL
    induction bL with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, (none, none), mkE [] [] acc []⟩ =
            some ⟨some 3, (none, none), mkE [] [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, Nat.mul_zero, List.replicate_zero, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b bL ih =>
        intro acc
        have hs : tm.step ⟨some 2, (none, none), mkE [] (b :: bL) acc []⟩ =
            some ⟨some 2, (none, none), mkE [] bL (false :: false :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkE, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih (false :: false :: acc)
        have hrep : List.replicate (2 * bL.length) false ++ false :: false :: acc =
            List.replicate (2 * (b :: bL).length) false ++ acc := by
          have h2 : 2 * (bL.length + 1) = (2 * bL.length + 1) + 1 := by omega
          simp only [List.length_cons, h2, List.replicate_succ', List.append_assoc, List.cons_append,
            List.nil_append]
        rw [hrep] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 7 * Polynomial.X + Polynomial.C 4
    outputsFun := fun z => by
      let bL := (unpairBits z).1
      let y := (unpairBits z).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (encodeZ bL.length y)) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 3 (encodeZ bL.length y)) 2 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 1 bL.reverse) 0 y =
          mkE y bL.reverse [] [] := by
        funext k; fin_cases k <;> simp [mkE]
      rw [hm1] at hp1
      have hp2 := henc y bL.reverse []
      simp only [List.append_nil] at hp2
      have hp3 := hpad (bL.reverse.drop y.length) (encodeChunk y).reverse
      have hm3 : mkE [] [] (List.replicate (2 * (bL.reverse.drop y.length).length) false ++
            (encodeChunk y).reverse) [] =
          Function.update (Function.update (fun _ : Fin 4 => ([] : List Bool)) 3 []) 2
            (encodeZ bL.length y).reverse := by
        funext k; fin_cases k <;> simp [mkE, encodeZ]
      rw [hm3] at hp3
      have hp4 := evalsToInTime_revMove tm.m 2 3 (by decide) 3 none rfl
        (encodeZ bL.length y).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hb : bL.length ≤ z.length := unpairBits_fst_length_le z
      have hy : y.length ≤ z.length := unpairBits_snd_length_le z
      have hez : (encodeZ bL.length y).length = 2 * y.length + 2 * (bL.length - y.length) := by
        simp [encodeZ, encodeChunk_length]
      simp only [List.length_drop, List.length_reverse, hez, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [bL, y] at hb hy ⊢
      omega }⟩

/-- Padded slicing: given `z` representing `((l, startU), lenU)`, output
`List.ofFn fun a : Fin lenU.length => l.getD (startU.length + a.1) false`. -/
theorem isRawPolyFun_slicePad :
    IsRawPolyFun (fun z =>
      let u1 := (unpairBits z).1
      let len := (unpairBits z).2.length
      let l := (unpairBits u1).1
      let start := (unpairBits u1).2.length
      List.ofFn fun a : Fin len => l.getD (start + a.1) false) := by
  -- Stacks (Fin 7): 0 = inp/lenU, 1 = u1Rev, 2 = u1Fwd/startU, 3 = lRev, 4 = lFwd, 5 = scr, 6 = out.
  let tm : FinTM2 :=
    { K := Fin 7
      k₀ := 0
      k₁ := 6
      Γ := fun _ => Bool
      Λ := Fin 8
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 => stmtUnpair 2 3 2 (some 3)
        | 3 => stmtRevMove 3 4 3 (some 4)
        | 4 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 4 (fun _ _ => (none, none)) (.goto fun _ => 4))
                (.load (fun _ => (none, none)) (.goto fun _ => 5)))
        | 5 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 4 (fun _ o2 => (none, o2))
                  (.push 5 (fun v => v.2.getD false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 5))))
                (.load (fun _ => (none, none)) (.goto fun _ => 6)))
        | 6 => stmtDrain 4 6 (some 7)
        | 7 => stmtRevMove 5 6 7 none }
  let mkS (s0 s1 s2 s3 s4 s5 s6 : List Bool) : Fin 7 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  have hskip : ∀ (st l lenU : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, (none, none), mkS lenU [] st [] l [] []⟩
        (some ⟨some 5, (none, none), mkS lenU [] [] [] (l.drop st.length) [] []⟩)
        (st.length + 1) := by
    intro st
    induction st with
    | nil =>
        intro l lenU
        have hs : tm.step ⟨some 4, (none, none), mkS lenU [] [] [] l [] []⟩ =
            some ⟨some 5, (none, none), mkS lenU [] [] [] l [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b st ih =>
        intro l lenU
        have hs : tm.step ⟨some 4, (none, none), mkS lenU [] (b :: st) [] l [] []⟩ =
            some ⟨some 4, (none, none), mkS lenU [] st [] l.tail [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        have hrest := ih l.tail lenU
        have hd : l.tail.drop st.length = l.drop (b :: st).length := by cases l <;> simp
        rw [hd] at hrest
        exact evalsToInTime_step hs hrest
  have htake : ∀ (lenU l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 5, (none, none), mkS lenU [] [] [] l acc []⟩
        (some ⟨some 6, (none, none),
          mkS [] [] [] [] (l.drop lenU.length)
            ((List.ofFn fun a : Fin lenU.length => l.getD a.1 false).reverse ++ acc) []⟩)
        (lenU.length + 1) := by
    intro lenU
    induction lenU with
    | nil =>
        intro l acc
        have hs : tm.step ⟨some 5, (none, none), mkS [] [] [] [] l acc []⟩ =
            some ⟨some 6, (none, none), mkS [] [] [] [] l acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; funext k; fin_cases k <;> simp
        rw [List.length_nil, List.drop_zero, List.ofFn_zero, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b lenU ih =>
        intro l acc
        have hs : tm.step ⟨some 5, (none, none), mkS (b :: lenU) [] [] [] l acc []⟩ =
            some ⟨some 5, (none, none), mkS lenU [] [] [] l.tail (l.getD 0 false :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          have h0 : l.head?.getD false = l.getD 0 false := by cases l <;> rfl
          congr 1; congr 1; funext k; fin_cases k <;> simp [h0]
        have hrest := ih l.tail (l.getD 0 false :: acc)
        have hd : l.tail.drop lenU.length = l.drop (b :: lenU).length := by cases l <;> simp
        have hof : (List.ofFn fun a : Fin lenU.length => l.tail.getD a.1 false).reverse ++
              l.getD 0 false :: acc =
            (List.ofFn fun a : Fin (b :: lenU).length => l.getD a.1 false).reverse ++ acc := by
          have hcons : (List.ofFn fun a : Fin (b :: lenU).length => l.getD a.1 false) =
              l.getD 0 false :: List.ofFn fun a : Fin lenU.length => l.tail.getD a.1 false := by
            rw [List.length_cons, List.ofFn_succ]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi₁ hi₂
            simp only [List.getElem_ofFn, Fin.val_succ]
            cases l <;> simp
          rw [hcons, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hd, hof] at hrest
        exact evalsToInTime_step hs hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 8
    outputsFun := fun z => by
      let u1 := (unpairBits z).1
      let lenU := (unpairBits z).2
      let l := (unpairBits u1).1
      let st := (unpairBits u1).2
      let res : List Bool := List.ofFn fun a : Fin lenU.length => l.getD (st.length + a.1) false
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun z) =
          ⟨some 0, (none, none), Function.update (Function.update (fun _ => []) 1 []) 0 z⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun res) =
          ⟨none, (none, none), Function.update (Function.update (fun _ => []) 6 res) 5 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl z [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 1 u1.reverse) 0 lenU =
          Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 2 []) 1 u1.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl u1.reverse []
        (Function.update (fun _ => []) 0 lenU)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 2 u1) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 3 []) 2 u1 := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := evalsToInTime_unpair tm.m 2 3 (by decide) 2 (some 3) rfl u1 []
        (Function.update (fun _ => []) 0 lenU)
      simp only [List.append_nil] at hp3
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool))
            0 lenU) 3 l.reverse) 2 st =
          Function.update (Function.update (Function.update (Function.update
            (fun _ : Fin 7 => ([] : List Bool)) 0 lenU) 2 st) 4 []) 3 l.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := evalsToInTime_revMove tm.m 3 4 (by decide) 3 (some 4) rfl l.reverse []
        (Function.update (Function.update (fun _ => []) 0 lenU) 2 st)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hm4 : Function.update (Function.update (Function.update (Function.update
            (fun _ : Fin 7 => ([] : List Bool)) 0 lenU) 2 st) 4 l) 3 [] =
          mkS lenU [] st [] l [] [] := by
        funext k; fin_cases k <;> simp [mkS]
      rw [hm4] at hp4
      have hp5 := hskip st l lenU
      have hp6 := htake lenU (l.drop st.length) []
      simp only [List.append_nil] at hp6
      have hresEq : (List.ofFn fun a : Fin lenU.length => (l.drop st.length).getD a.1 false) = res := by
        apply List.ext_getElem (by simp [res])
        intro i hi₁ hi₂
        simp [res, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hresEq] at hp6
      have hm6 : mkS [] [] [] [] ((l.drop st.length).drop lenU.length) res.reverse [] =
          Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 5 res.reverse)
            4 ((l.drop st.length).drop lenU.length) := by
        funext k; fin_cases k <;> simp [mkS]
      rw [hm6] at hp6
      have hp7 := evalsToInTime_drain tm.m 4 6 (some 7) rfl
        ((l.drop st.length).drop lenU.length) (Function.update (fun _ => []) 5 res.reverse)
      have hm7 : Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 5 res.reverse) 4 [] =
          Function.update (Function.update (fun _ : Fin 7 => ([] : List Bool)) 6 []) 5 res.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm7] at hp7
      have hp8 := evalsToInTime_revMove tm.m 5 6 (by decide) 7 none rfl res.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hu1 : u1.length ≤ z.length := unpairBits_fst_length_le z
      have hlen : lenU.length ≤ z.length := unpairBits_snd_length_le z
      have hl : l.length ≤ u1.length := unpairBits_fst_length_le u1
      have hst : st.length ≤ u1.length := unpairBits_snd_length_le u1
      have hresLen : res.length = lenU.length := by simp [res]
      simp only [List.length_drop, hresLen, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      dsimp only [u1, lenU, l, st] at hu1 hlen hl hst ⊢
      omega }⟩


end LeafPrimitives

section ConcretePolyPredClass

/-- Boolean disjunction `L₁ x || L₂ x` is raw polynomial-time. -/
theorem isRawPolyLang_or {L₁ L₂ : List Bool → Bool}
    (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => L₁ x || L₂ x) := by
  have hEq : (fun x => L₁ x || L₂ x) = (fun x => !(!L₁ x && !L₂ x)) := by
    funext x; cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact isRawPolyLang_not (isRawPolyLang_and (isRawPolyLang_not h₁) (isRawPolyLang_not h₂))

/-- Boolean conditional `if C x then L₁ x else L₂ x` is raw polynomial-time. -/
theorem isRawPolyLang_ite {C L₁ L₂ : List Bool → Bool}
    (hC : IsRawPolyLang C) (h₁ : IsRawPolyLang L₁) (h₂ : IsRawPolyLang L₂) :
    IsRawPolyLang (fun x => if C x then L₁ x else L₂ x) := by
  have hEq : (fun x => if C x then L₁ x else L₂ x) =
      (fun x => (C x && L₁ x) || (!C x && L₂ x)) := by
    funext x; cases C x <;> cases L₁ x <;> cases L₂ x <;> rfl
  rw [hEq]
  exact isRawPolyLang_or (isRawPolyLang_and hC h₁) (isRawPolyLang_and (isRawPolyLang_not hC) h₂)

private theorem isRawPolyFun_congr {f g : List Bool → List Bool} (hf : IsRawPolyFun f)
    (h : ∀ x, f x = g x) : IsRawPolyFun g := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem isRawPolyLang_congr {L₁ L₂ : List Bool → Bool} (h₁ : IsRawPolyLang L₁)
    (h : ∀ x, L₁ x = L₂ x) : IsRawPolyLang L₂ := by
  rwa [show L₂ = L₁ from funext fun x => (h x).symm]

private theorem isRawPolyFun_unaryMul_of {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => List.replicate ((f z).length * (g z).length) false) :=
  isRawPolyFun_congr (isRawPolyFun_comp isRawPolyFun_unaryMul (isRawPolyFun_pair hf hg))
    (fun z => by simp)

private theorem isRawPolyFun_unaryMin_of {f g : List Bool → List Bool}
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun z => List.replicate (min (f z).length (g z).length) false) :=
  isRawPolyFun_congr (isRawPolyFun_comp isRawPolyFun_unaryMin (isRawPolyFun_pair hf hg))
    (fun z => by simp)

private theorem isRawPolyFun_countTrue_of {f : List Bool → List Bool} (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => List.replicate ((f z).count true) false) :=
  isRawPolyFun_comp isRawPolyFun_countTrue hf

/-- Unary evaluation of any `ℕ`-coefficient polynomial `p` on input length is raw polynomial-time. -/
theorem isRawPolyFun_evalPoly (p : Polynomial ℕ) :
    IsRawPolyFun (fun x => List.replicate (p.eval x.length) false) := by
  have hpow : ∀ n : ℕ, IsRawPolyFun (fun x => List.replicate (x.length ^ n) false) := by
    intro n
    induction n with
    | zero =>
        simpa using isRawPolyFun_const [false]
    | succ n ih =>
        exact isRawPolyFun_congr (isRawPolyFun_unaryMul_of ih isRawPolyFun_toUnaryLen)
          (fun x => by simp [pow_succ])
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q ihp ihq
    exact isRawPolyFun_congr (isRawPolyFun_append ihp ihq)
      (fun x => by rw [Polynomial.eval_add, List.replicate_add])
  · intro n a
    exact isRawPolyFun_congr
      (isRawPolyFun_unaryMul_of (isRawPolyFun_const (List.replicate a false)) (hpow n))
      (fun x => by simp [Polynomial.eval_monomial])

private theorem isRawPolyFun_evalPoly_of (p : Polynomial ℕ) {f : List Bool → List Bool}
    (hf : IsRawPolyFun f) :
    IsRawPolyFun (fun z => List.replicate (p.eval (f z).length) false) :=
  isRawPolyFun_comp (isRawPolyFun_evalPoly p) hf

/-- Polynomial length comparison `(f z).length ≤ p.eval (g z).length` is raw polynomial-time. -/
theorem isRawPolyLang_len_le_poly {f g : List Bool → List Bool} (p : Polynomial ℕ)
    (hf : IsRawPolyFun f) (hg : IsRawPolyFun g) :
    IsRawPolyLang (fun z => decide ((f z).length ≤ p.eval (g z).length)) :=
  isRawPolyLang_congr
    (isRawPolyLang_comp isRawPolyLang_unaryLe (isRawPolyFun_pair hf (isRawPolyFun_evalPoly_of p hg)))
    (fun z => by simp)

/-- Adaptive polynomial-time bit-accumulation loop is raw polynomial-time. -/
theorem isRawPolyFun_bitLoop {stepBit : List Bool → Bool} {g : List Bool → List Bool}
    (q : Polynomial ℕ) (hStep : IsRawPolyLang stepBit) (hg : IsRawPolyFun g) :
    IsRawPolyFun (fun u => bitLoop stepBit (q.eval (g u).length) u) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp (raw_bitLoop_fun hStep)
      (isRawPolyFun_pair isRawPolyFun_id (isRawPolyFun_evalPoly_of q hg)))
    (fun u => by simp)

private theorem isRawPolyFun_slicePad_of' {fl fs flen : List Bool → List Bool}
    (hl : IsRawPolyFun fl) (hs : IsRawPolyFun fs) (hlen : IsRawPolyFun flen) :
    IsRawPolyFun (fun z =>
      List.ofFn fun a : Fin (flen z).length => (fl z).getD ((fs z).length + a.1) false) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp isRawPolyFun_slicePad (isRawPolyFun_pair (isRawPolyFun_pair hl hs) hlen))
    (fun z => by simp)

private theorem isRawPolyLang_getD_of {fl fi : List Bool → List Bool}
    (hl : IsRawPolyFun fl) (hi : IsRawPolyFun fi) :
    IsRawPolyLang (fun z => (fl z).getD (fi z).length false) :=
  isRawPolyLang_congr
    (isRawPolyLang_comp isRawPolyLang_head_bit
      (isRawPolyFun_slicePad_of' hl hi (isRawPolyFun_const [false])))
    (fun z => by simp [List.getD_eq_getElem?_getD])

private theorem isRawPolyFun_encodeZ_of {fb fy : List Bool → List Bool}
    (hb : IsRawPolyFun fb) (hy : IsRawPolyFun fy) :
    IsRawPolyFun (fun z => encodeZ (fb z).length (fy z)) :=
  isRawPolyFun_congr
    (isRawPolyFun_comp isRawPolyFun_encodeZ (isRawPolyFun_pair hb hy))
    (fun z => by simp)

/-- `klPrefixQuery p₁ p₂` is raw polynomial-time. -/
theorem isRawPolyFun_klPrefixQuery (p₁ p₂ : Polynomial ℕ) :
    IsRawPolyFun (klPrefixQuery p₁ p₂) := by
  let fU2 : List Bool → List Bool := fun u => (unpairBits u).1
  let fAcc : List Bool → List Bool := fun u => (unpairBits u).2
  let fU1 : List Bool → List Bool := fun u => (unpairBits (fU2 u)).1
  let fY : List Bool → List Bool := fun u => (unpairBits (fU2 u)).2
  let fX : List Bool → List Bool := fun u => (unpairBits (fU1 u)).1
  have hfU2 : IsRawPolyFun fU2 := isRawPolyFun_fst_unpair
  have hfAcc : IsRawPolyFun fAcc := isRawPolyFun_snd_unpair
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU2
  have hfY : IsRawPolyFun fY := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU2
  have hfX : IsRawPolyFun fX := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfP1 := isRawPolyFun_evalPoly_of p₁ hfX
  have hfTwoQ := isRawPolyFun_evalPoly_of (Polynomial.C 2 * klWitnessBoundPoly p₁ p₂) hfX
  have hfEncY := isRawPolyFun_encodeZ_of hfP1 hfY
  have hfEncAcc := isRawPolyFun_encodeZ_of hfTwoQ (isRawPolyFun_append hfAcc (isRawPolyFun_const [true]))
  refine isRawPolyFun_congr (isRawPolyFun_pair (isRawPolyFun_pair hfX hfEncY) hfEncAcc) (fun u => ?_)
  dsimp only [klPrefixQuery, fX, fY, fAcc, fU1, fU2]
  simp only [List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C]

/-! ### Circuit Value Problem (`cvpEval`) via `raw_bitLoop_fun` -/

private lemma count_true_ofFn_getD_eq_drop_take (l : List Bool) (start len : ℕ) :
    (List.ofFn fun a : Fin len => l.getD (start + a.1) false).count true =
      ((l.drop start).take len).count true := by
  have hEq : (List.ofFn fun a : Fin len => l.getD (start + a.1) false) =
      (l.drop start).take len ++ List.replicate (len - ((l.drop start).take len).length) false := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_replicate, List.length_take,
        List.length_drop]
      omega
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
      by_cases hlt : i < ((l.drop start).take len).length
      · rw [List.getElem_append_left hlt]
        have hlt' : start + i < l.length := by
          simp only [List.length_take, List.length_drop] at hlt
          omega
        simp [List.getElem?_eq_getElem hlt', List.getElem_take, List.getElem_drop]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        simp only [List.getElem_replicate]
        have hge : l.length ≤ start + i := by
          simp only [List.length_take, List.length_drop] at hlt
          omega
        simp [List.getElem?_eq_none hge]
  rw [hEq, List.count_append, List.count_replicate]
  simp

private lemma take_drop_take_of_add_le (l : List Bool) (start a W G : ℕ) (h : a + W ≤ G) :
    (((l.drop start).take G).drop a).take W = (l.drop (start + a)).take W := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < W
  · have hai : a + i < G := by omega
    simp [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_take_of_lt hai,
      Nat.add_assoc]
  · simp [hi]

/-- One-gate evaluation step for `cvpEval` inside `bitLoop`. -/
private def cvpStepBit (mPoly sPoly : Polynomial ℕ) (w : List Bool) : Bool :=
  let u := (unpairBits w).1
  let acc := (unpairBits w).2
  let u1 := (unpairBits u).1
  let tag := (unpairBits u).2
  let encD := (unpairBits u1).1
  let inp := (unpairBits u1).2
  let m := mPoly.eval tag.length
  let s := sPoly.eval tag.length
  let W := m + s
  let G := 3 + 2 * W
  let off := acc.length * G
  let wires := (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ acc
  let maxIdx := wires.tail.length
  let b0 := encD.getD off false
  let b1 := encD.getD (off + 1) false
  let b2 := encD.getD (off + 2) false
  let w1 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + a.1) false).count true) maxIdx
  let w2 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + W + a.1) false).count true) maxIdx
  let val1 := wires.getD w1 false
  let val2 := wires.getD w2 false
  if !b0 && !b1 && !b2 then false
  else if !b0 && !b1 && b2 then true
  else if !b0 && b1 && !b2 then !val1
  else if b0 && !b1 && !b2 then val1 && val2
  else val1 || val2

private theorem isRawPolyLang_cvpStepBit (mPoly sPoly : Polynomial ℕ) :
    IsRawPolyLang (cvpStepBit mPoly sPoly) := by
  let fU : List Bool → List Bool := fun w => (unpairBits w).1
  let fAcc : List Bool → List Bool := fun w => (unpairBits w).2
  let fU1 : List Bool → List Bool := fun w => (unpairBits (fU w)).1
  let fTag : List Bool → List Bool := fun w => (unpairBits (fU w)).2
  let fEncD : List Bool → List Bool := fun w => (unpairBits (fU1 w)).1
  let fInp : List Bool → List Bool := fun w => (unpairBits (fU1 w)).2
  have hfU : IsRawPolyFun fU := isRawPolyFun_fst_unpair
  have hfAcc : IsRawPolyFun fAcc := isRawPolyFun_snd_unpair
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU
  have hfTag : IsRawPolyFun fTag := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU
  have hfEncD : IsRawPolyFun fEncD := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfInp : IsRawPolyFun fInp := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU1
  let fM : List Bool → List Bool := fun w => List.replicate (mPoly.eval (fTag w).length) false
  let fS : List Bool → List Bool := fun w => List.replicate (sPoly.eval (fTag w).length) false
  have hfM : IsRawPolyFun fM := isRawPolyFun_evalPoly_of mPoly hfTag
  have hfS : IsRawPolyFun fS := isRawPolyFun_evalPoly_of sPoly hfTag
  let fW : List Bool → List Bool := fun w => List.replicate (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) false
  have hfW : IsRawPolyFun fW :=
    isRawPolyFun_congr (isRawPolyFun_append hfM hfS) (fun w => by
      dsimp only [fM, fS, fW]; rw [List.replicate_add])
  let fG : List Bool → List Bool := fun w => List.replicate (3 + 2 * (fW w).length) false
  have hfG : IsRawPolyFun fG :=
    isRawPolyFun_congr
      (isRawPolyFun_append (isRawPolyFun_const [false, false, false]) (isRawPolyFun_append hfW hfW))
      (fun w => by
        dsimp only [fG, fW]
        rw [show ([false, false, false] : List Bool) = List.replicate 3 false from rfl,
          List.length_replicate, Nat.two_mul, List.replicate_append_replicate,
          List.replicate_append_replicate])
  let fOff : List Bool → List Bool := fun w => List.replicate ((fAcc w).length * (fG w).length) false
  have hfOff : IsRawPolyFun fOff := isRawPolyFun_unaryMul_of hfAcc hfG
  let fInpPad : List Bool → List Bool :=
    fun w => List.ofFn fun a : Fin (mPoly.eval (fTag w).length) => (fInp w).getD a.1 false
  have hfInpPad : IsRawPolyFun fInpPad :=
    isRawPolyFun_congr (isRawPolyFun_slicePad_of' hfInp (isRawPolyFun_const []) hfM) (fun w => by
      dsimp only [fInpPad, fM]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp)
  let fWires : List Bool → List Bool := fun w => fInpPad w ++ fAcc w
  let fMaxIdx : List Bool → List Bool := fun w => (fWires w).tail
  have hfWires : IsRawPolyFun fWires := isRawPolyFun_append hfInpPad hfAcc
  have hfMaxIdx : IsRawPolyFun fMaxIdx := isRawPolyFun_comp isRawPolyFun_tail hfWires
  let fOff1 : List Bool → List Bool := fun w => fOff w ++ [false]
  let fOff2 : List Bool → List Bool := fun w => fOff w ++ [false, false]
  let fOff3 : List Bool → List Bool := fun w => fOff w ++ [false, false, false]
  let fOff3W : List Bool → List Bool := fun w => fOff3 w ++ fW w
  have hfOff1 : IsRawPolyFun fOff1 := isRawPolyFun_append hfOff (isRawPolyFun_const [false])
  have hfOff2 : IsRawPolyFun fOff2 := isRawPolyFun_append hfOff (isRawPolyFun_const [false, false])
  have hfOff3 : IsRawPolyFun fOff3 := isRawPolyFun_append hfOff (isRawPolyFun_const [false, false, false])
  have hfOff3W : IsRawPolyFun fOff3W := isRawPolyFun_append hfOff3 hfW
  have hb0 := isRawPolyLang_getD_of hfEncD hfOff
  have hb1 := isRawPolyLang_getD_of hfEncD hfOff1
  have hb2 := isRawPolyLang_getD_of hfEncD hfOff2
  have hfW1Slice := isRawPolyFun_slicePad_of' hfEncD hfOff3 hfW
  have hfW2Slice := isRawPolyFun_slicePad_of' hfEncD hfOff3W hfW
  have hfW1Idx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfW1Slice) hfMaxIdx
  have hfW2Idx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfW2Slice) hfMaxIdx
  have hVal1 := isRawPolyLang_getD_of hfWires hfW1Idx
  have hVal2 := isRawPolyLang_getD_of hfWires hfW2Idx
  have hGate :=
    isRawPolyLang_ite
      (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) (isRawPolyLang_not hb1))
        (isRawPolyLang_not hb2))
      (isRawPolyLang_const false)
      (isRawPolyLang_ite
        (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) (isRawPolyLang_not hb1)) hb2)
        (isRawPolyLang_const true)
        (isRawPolyLang_ite
          (isRawPolyLang_and (isRawPolyLang_and (isRawPolyLang_not hb0) hb1) (isRawPolyLang_not hb2))
          (isRawPolyLang_not hVal1)
          (isRawPolyLang_ite
            (isRawPolyLang_and (isRawPolyLang_and hb0 (isRawPolyLang_not hb1)) (isRawPolyLang_not hb2))
            (isRawPolyLang_and hVal1 hVal2)
            (isRawPolyLang_or hVal1 hVal2))))
  refine isRawPolyLang_congr hGate (fun w => ?_)
  have hLOff : (fOff w).length = (fAcc w).length * (3 + 2 * (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length)) := by
    simp [fOff, fG, fW]
  have hLOff1 : (fOff1 w).length = (fOff w).length + 1 := by simp [fOff1]
  have hLOff2 : (fOff2 w).length = (fOff w).length + 2 := by simp [fOff2]
  have hLOff3 : (fOff3 w).length = (fOff w).length + 3 := by simp [fOff3]
  have hLOff3W : (fOff3W w).length = (fOff w).length + 3 + (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) := by
    simp [fOff3W, fOff3, fW]; omega
  have hLW : (fW w).length = mPoly.eval (fTag w).length + sPoly.eval (fTag w).length := by
    simp [fW]
  have hS1 : (List.ofFn fun a : Fin (fW w).length => (fEncD w).getD ((fOff3 w).length + a.1) false) =
      (List.ofFn fun a : Fin (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) =>
        (fEncD w).getD ((fOff w).length + 3 + a.1) false) := by
    apply List.ext_getElem
    · simp [hLW]
    · intro i hi₁ hi₂; simp [hLOff3]
  have hS2 : (List.ofFn fun a : Fin (fW w).length => (fEncD w).getD ((fOff3W w).length + a.1) false) =
      (List.ofFn fun a : Fin (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) =>
        (fEncD w).getD ((fOff w).length + 3 + (mPoly.eval (fTag w).length + sPoly.eval (fTag w).length) + a.1) false) := by
    apply List.ext_getElem
    · simp [hLW]
    · intro i hi₁ hi₂; simp [hLOff3W]
  simp only [complLang, List.length_replicate, hS1, hS2, hLOff1, hLOff2, hLOff]
  rfl

private lemma cvp_wires_loop_invariant (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n)
    (u : List Bool) :
    let u1 := (unpairBits u).1
    let tag := (unpairBits u).2
    let encD := (unpairBits u1).1
    let inp := (unpairBits u1).2
    let m := mPoly.eval tag.length
    let s := sPoly.eval tag.length
    let c := decodeCircuit (s := s) (hm tag.length) encD
    let xVec := listToVec m inp
    ∀ (k : ℕ) (hk : k ≤ s),
      (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ bitLoop (cvpStepBit mPoly sPoly) k u =
        List.ofFn (evalWires c.gates xVec k hk) := by
  intro u1 tag encD inp m s c xVec k
  induction k with
  | zero =>
      intro _
      simp only [bitLoop, List.append_nil]
      apply List.ext_getElem
      · simp [m]
      · intro i hi₁ hi₂
        simp [evalWires, xVec, listToVec]
  | succ k ih =>
      intro hk
      have hk' : k ≤ s := Nat.le_of_succ_le hk
      have hIH := ih hk'
      simp only [bitLoop, ← List.append_assoc, hIH]
      have hStep : cvpStepBit mPoly sPoly (pairBits u (bitLoop (cvpStepBit mPoly sPoly) k u)) =
          evalGate (evalWires c.gates xVec k hk') (c.gates ⟨k, hk⟩) := by
        unfold cvpStepBit
        rw [unpairBits_pairBits]
        dsimp only
        rw [bitLoop_length]
        change (let W := m + s
          let G := 3 + 2 * W
          let off := k * G
          let wires := (List.ofFn fun a : Fin m => inp.getD a.1 false) ++ bitLoop (cvpStepBit mPoly sPoly) k u
          let maxIdx := wires.tail.length
          let b0 := encD.getD off false
          let b1 := encD.getD (off + 1) false
          let b2 := encD.getD (off + 2) false
          let w1 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + a.1) false).count true) maxIdx
          let w2 := min ((List.ofFn fun a : Fin W => encD.getD (off + 3 + W + a.1) false).count true) maxIdx
          let val1 := wires.getD w1 false
          let val2 := wires.getD w2 false
          if !b0 && !b1 && !b2 then false
          else if !b0 && !b1 && b2 then true
          else if !b0 && b1 && !b2 then !val1
          else if b0 && !b1 && !b2 then val1 && val2
          else val1 || val2) = _
        dsimp only
        rw [hIH]
        have hTailLen : (List.ofFn (evalWires c.gates xVec k hk')).tail.length = m + k - 1 := by
          simp [m]
        rw [hTailLen]
        set W := m + s
        set G := 3 + 2 * W
        have hb0 : encD.getD (k * G) false = ((encD.drop (k * G)).take G).getD 0 false := by
          have h0 : 0 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h0, List.getElem?_drop]
        have hb1 : encD.getD (k * G + 1) false = ((encD.drop (k * G)).take G).getD 1 false := by
          have h1 : 1 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h1, List.getElem?_drop]
        have hb2 : encD.getD (k * G + 2) false = ((encD.drop (k * G)).take G).getD 2 false := by
          have h2 : 2 < G := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h2, List.getElem?_drop]
        have hw1Cnt : (List.ofFn fun a : Fin W => encD.getD (k * G + 3 + a.1) false).count true =
            ((((encD.drop (k * G)).take G).drop 3).take W).count true := by
          rw [count_true_ofFn_getD_eq_drop_take, take_drop_take_of_add_le encD (k * G) 3 W G (by omega)]
        have hw2Cnt : (List.ofFn fun a : Fin W => encD.getD (k * G + 3 + W + a.1) false).count true =
            ((((encD.drop (k * G)).take G).drop (3 + W)).take W).count true := by
          rw [count_true_ofFn_getD_eq_drop_take,
            show k * G + 3 + W = k * G + (3 + W) by omega,
            take_drop_take_of_add_le encD (k * G) (3 + W) W G (by omega)]
        have hmPos : 0 < m + k := by have := hm tag.length; dsimp only [m]; omega
        have hGetWire : ∀ (idx : ℕ) (hidx : idx < m + k),
            (List.ofFn (evalWires c.gates xVec k hk')).getD idx false =
              evalWires c.gates xVec k hk' ⟨idx, hidx⟩ := by
          intro idx hidx
          have hidx' : idx < mPoly.eval tag.length + k := hidx
          simp [List.getD_eq_getElem?_getD, hidx']
        have hw1Lt : min (((((encD.drop (k * G)).take G).drop 3).take W).count true) (m + k - 1) < m + k := by
          omega
        have hw2Lt : min (((((encD.drop (k * G)).take G).drop (3 + W)).take W).count true) (m + k - 1) < m + k := by
          omega
        rw [hb0, hb1, hb2, hw1Cnt, hw2Cnt, hGetWire _ hw1Lt, hGetWire _ hw2Lt]
        have hGateDef : c.gates ⟨k, hk⟩ =
            decodeGate W (by omega) ((encD.drop (k * G)).take G) := rfl
        rw [hGateDef]
        dsimp only [decodeGate, decodeWire]
        set b0 := ((encD.drop (k * G)).take G).getD 0 false
        set b1 := ((encD.drop (k * G)).take G).getD 1 false
        set b2 := ((encD.drop (k * G)).take G).getD 2 false
        cases b0 <;> cases b1 <;> cases b2 <;> rfl
      rw [hStep]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        simp only [List.getElem_ofFn, evalWires]
        by_cases hlt : i < mPoly.eval tag.length + k
        · rw [List.getElem_append_left (by simp; omega)]
          simp [hlt]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [hlt]

/-- The Circuit Value Problem `cvpEval mPoly sPoly hm` is raw polynomial-time. -/
theorem isRawPolyLang_cvpEval (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n) :
    IsRawPolyLang (cvpEval mPoly sPoly hm) := by
  let fU1 : List Bool → List Bool := fun u => (unpairBits u).1
  let fTag : List Bool → List Bool := fun u => (unpairBits u).2
  let fEncD : List Bool → List Bool := fun u => (unpairBits (fU1 u)).1
  let fInp : List Bool → List Bool := fun u => (unpairBits (fU1 u)).2
  have hfU1 : IsRawPolyFun fU1 := isRawPolyFun_fst_unpair
  have hfTag : IsRawPolyFun fTag := isRawPolyFun_snd_unpair
  have hfEncD : IsRawPolyFun fEncD := isRawPolyFun_comp isRawPolyFun_fst_unpair hfU1
  have hfInp : IsRawPolyFun fInp := isRawPolyFun_comp isRawPolyFun_snd_unpair hfU1
  let fM : List Bool → List Bool := fun u => List.replicate (mPoly.eval (fTag u).length) false
  let fS : List Bool → List Bool := fun u => List.replicate (sPoly.eval (fTag u).length) false
  have hfM : IsRawPolyFun fM := isRawPolyFun_evalPoly_of mPoly hfTag
  have hfS : IsRawPolyFun fS := isRawPolyFun_evalPoly_of sPoly hfTag
  let fW : List Bool → List Bool := fun u => List.replicate (mPoly.eval (fTag u).length + sPoly.eval (fTag u).length) false
  have hfW : IsRawPolyFun fW :=
    isRawPolyFun_congr (isRawPolyFun_append hfM hfS) (fun u => by
      dsimp only [fM, fS, fW]; rw [List.replicate_add])
  let fG : List Bool → List Bool := fun u => List.replicate (3 + 2 * (fW u).length) false
  have hfG : IsRawPolyFun fG :=
    isRawPolyFun_congr
      (isRawPolyFun_append (isRawPolyFun_const [false, false, false]) (isRawPolyFun_append hfW hfW))
      (fun u => by
        dsimp only [fG, fW]
        rw [show ([false, false, false] : List Bool) = List.replicate 3 false from rfl,
          List.length_replicate, Nat.two_mul, List.replicate_append_replicate,
          List.replicate_append_replicate])
  let fInpPad : List Bool → List Bool :=
    fun u => List.ofFn fun a : Fin (mPoly.eval (fTag u).length) => (fInp u).getD a.1 false
  have hfInpPad : IsRawPolyFun fInpPad :=
    isRawPolyFun_congr (isRawPolyFun_slicePad_of' hfInp (isRawPolyFun_const []) hfM) (fun u => by
      dsimp only [fInpPad, fM]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp)
  have hfLoop := isRawPolyFun_bitLoop sPoly (isRawPolyLang_cvpStepBit mPoly sPoly) hfTag
  let fAllWires : List Bool → List Bool :=
    fun u => fInpPad u ++ bitLoop (cvpStepBit mPoly sPoly) (sPoly.eval (fTag u).length) u
  have hfAllWires : IsRawPolyFun fAllWires := isRawPolyFun_append hfInpPad hfLoop
  have hfOutOff := isRawPolyFun_unaryMul_of hfS hfG
  have hfOutSlice := isRawPolyFun_slicePad_of' hfEncD hfOutOff hfW
  have hfOutIdx := isRawPolyFun_unaryMin_of (isRawPolyFun_countTrue_of hfOutSlice)
    (isRawPolyFun_comp isRawPolyFun_tail hfAllWires)
  have hfRes := isRawPolyLang_getD_of hfAllWires hfOutIdx
  refine isRawPolyLang_congr hfRes (fun u => ?_)
  dsimp only [cvpEval, PHCircuit.eval, fAllWires, fInpPad, Function.comp_apply]
  have hInv := cvp_wires_loop_invariant mPoly sPoly hm u (sPoly.eval (fTag u).length) le_rfl
  rw [hInv]
  set m := mPoly.eval (fTag u).length
  set s := sPoly.eval (fTag u).length
  set W := m + s
  set G := 3 + 2 * W
  have hOutOffLen : (fS u).length * (fG u).length = s * G := by
    simp [fS, fG, fW, G, W, s, m]
  have hWLen : (fW u).length = W := by simp [fW, W, m, s]
  have hSliceEq : (List.ofFn fun a : Fin (fW u).length =>
        (fEncD u).getD ((fS u).length * (fG u).length + a.1) false) =
      (List.ofFn fun a : Fin W => (fEncD u).getD (s * G + a.1) false) := by
    apply List.ext_getElem
    · simp [hWLen]
    · intro i hi₁ hi₂; simp [hOutOffLen]
  simp only [List.length_replicate]
  rw [hSliceEq, count_true_ofFn_getD_eq_drop_take (fEncD u) (s * G) W]
  have hTail : (List.ofFn (evalWires
      (decodeCircuit (s := s) (hm (fTag u).length) (fEncD u)).gates
      (listToVec m (fInp u)) s le_rfl)).tail.length = W - 1 := by
    simp [W, m]
  rw [hTail]
  have hmPos : 0 < W := by have := hm (fTag u).length; dsimp only [W, m]; omega
  have hLt : min ((((fEncD u).drop (s * G)).take W).count true) (W - 1) < W := by omega
  have hLt' : min ((((fEncD u).drop (s * G)).take W).count true) (W - 1) <
      mPoly.eval (unpairBits u).2.length + s := hLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hLt', Option.getD_some]
  rfl

/-- Every `IsPolyTime` bitstring function is polynomially length-bounded. -/
theorem isPolyTime_fun_poly_bound {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨h⟩ := hf
  refine ⟨h.outputPoly.comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  have hOut := h.output_length_le_outputPoly x
  change (bitEncode (f x)).length ≤ h.outputPoly.eval (bitEncode x).length at hOut
  rw [bitEncode_listBool_length, bitEncode_listBool_length] at hOut
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- **Concrete `FinTM2` Polynomial-Time `PolyPredClass` Instance (`concretePolyPredClass`):**
Instantiates `ComplexityTheory.PolynomialHierarchy.PolyPredClass` with concrete polynomial-time
`FinTM2` decidability (`ComplexityTheory.IsPolyTime`). Every field is backed by explicit
polynomial-time `FinTM2` constructions. -/
def concretePolyPredClass : PolyPredClass where
  langs := { L | ComplexityTheory.IsPolyTime L }
  funs := { f | ComplexityTheory.IsPolyTime f }
  fun_poly_bound hf := isPolyTime_fun_poly_bound hf
  const_mem b := (isPolyTime_iff_isRawPolyLang _).mpr (isRawPolyLang_const b)
  not_mem hL := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_not ((isPolyTime_iff_isRawPolyLang _).mp hL))
  and_mem h₁ h₂ := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_and ((isPolyTime_iff_isRawPolyLang _).mp h₁)
      ((isPolyTime_iff_isRawPolyLang _).mp h₂))
  comp_lang hL hf := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_comp ((isPolyTime_iff_isRawPolyLang _).mp hL)
      ((isPolyTime_iff_isRawPolyFun _).mp hf))
  id_fun := isPolyTime_id
  const_fun c := (isPolyTime_iff_isRawPolyFun _).mpr (isRawPolyFun_const c)
  comp_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_comp ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  fst_unpair_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_fst_unpair
  snd_unpair_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_snd_unpair
  pair_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_pair ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  append_fun hf hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_append ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  len_le_poly_mem p hf hg := (isPolyTime_iff_isRawPolyLang _).mpr
    (isRawPolyLang_len_le_poly p ((isPolyTime_iff_isRawPolyFun _).mp hf)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  bitLoop_fun q hStep hg := (isPolyTime_iff_isRawPolyFun _).mpr
    (isRawPolyFun_bitLoop q ((isPolyTime_iff_isRawPolyLang _).mp hStep)
      ((isPolyTime_iff_isRawPolyFun _).mp hg))
  decodeZ_fun := (isPolyTime_iff_isRawPolyFun _).mpr isRawPolyFun_decodeZ
  klPrefixQuery_fun p₁ p₂ := (isPolyTime_iff_isRawPolyFun _).mpr (isRawPolyFun_klPrefixQuery p₁ p₂)
  cvp_mem mPoly sPoly hm := (isPolyTime_iff_isRawPolyLang _).mpr (isRawPolyLang_cvpEval mPoly sPoly hm)

end ConcretePolyPredClass

/-!
## Section 6: Exact Bridges to `R6` Binary-Gate Circuits, `InPi2`/`InSigma2`, and `OMA.solution`
-/

section KarpLiptonBridges

/-- Exact identity `Σ₁ᵖ = NP`. -/
theorem concreteSigmaP_one_eq_NP :
    SigmaP concretePolyPredClass 1 = ComplexityTheory.NP := by
  ext L
  constructor
  · rintro ⟨p, R, hR, hSpec⟩
    refine ⟨p, fun q => R (pairBits q.1 q.2), isPolyTime_pairBits_to_prod hR, hSpec⟩
  · rintro ⟨p, R, hR, hSpec⟩
    refine ⟨p, fun z => R (unpairBits z), isPolyTime_prod_to_pairBits hR, fun x => ?_⟩
    simpa [unpairBits_pairBits] using hSpec x

/-- Transcoder from `bitEncode (x, (y, z))` to raw `pairBits x (pairBits y z)`. -/
private noncomputable def tripleProdToTriplePairBitsTM :
    TM2ComputableInPolyTime (bitEncode : List Bool × List Bool × List Bool → List Bool)
      (id : List Bool → List Bool) (fun t => pairBits t.1 (pairBits t.2.1 t.2.2)) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1 == some true)
                (.pop 0 (fun v _ => v)
                  (.pop 0 (fun v _ => v)
                    (.pop 0 (fun _ o => (o, none))
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun v => v.1.getD false)
                              (.load (fun _ => (none, none)) (.goto fun _ => 0)))))))))
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
        | 1 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1 == some true)
                (.pop 0 (fun v _ => v)
                  (.pop 0 (fun v _ => v)
                    (.pop 0 (fun _ o => (o, none))
                      (.pop 0 (fun v _ => v)
                        (.pop 0 (fun v _ => v)
                          (.push 1 (fun _ => true)
                            (.push 1 (fun v => v.1.getD false)
                              (.load (fun _ => (none, none)) (.goto fun _ => 1)))))))))
                (.push 1 (fun _ => false)
                  (.push 1 (fun _ => false)
                    (.load (fun _ => (none, none)) (.goto fun _ => 2)))))
        | 2 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.pop 0 (fun _ o => (o, none))
                  (.pop 0 (fun v _ => v)
                    (.push 1 (fun v => v.1.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 2)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 3)))
        | 3 => stmtRevMove 1 2 3 none }
  have hreadX : ∀ (x rest acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 0, (none, none),
          Function.update (Function.update S 1 acc) 0 (delimit (bitEncode x) ++ rest)⟩
        (some ⟨some 1, (none, none),
          Function.update (Function.update S 1 (false :: false :: (encodeChunk x).reverse ++ acc))
            0 rest⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode ([] : List Bool)) ++ rest)⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (false :: false :: acc)) 0 rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_nil,
            List.cons_append, List.nil_append, Function.update_self, List.head?_cons,
            List.tail_cons, Function.update_idem]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [show encodeChunk [] = [] from rfl, List.reverse_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 0, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode (b :: x)) ++ rest)⟩ =
            some ⟨some 0, (none, none),
              Function.update (Function.update S 1 (b :: true :: acc)) 0
                (delimit (bitEncode x) ++ rest)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_cons,
            List.cons_append, Function.update_self, List.head?_cons, List.tail_cons,
            beq_self_eq_true, cond_true, Option.getD_some, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih rest (b :: true :: acc) S
        have heq : false :: false :: (encodeChunk x).reverse ++ b :: true :: acc =
            false :: false :: (encodeChunk (b :: x)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadY : ∀ (y rest acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 1, (none, none),
          Function.update (Function.update S 1 acc) 0 (delimit (bitEncode y) ++ rest)⟩
        (some ⟨some 2, (none, none),
          Function.update (Function.update S 1 (false :: false :: (encodeChunk y).reverse ++ acc))
            0 rest⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode ([] : List Bool)) ++ rest)⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 1 (false :: false :: acc)) 0 rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_nil,
            List.cons_append, List.nil_append, Function.update_self, List.head?_cons,
            List.tail_cons, Function.update_idem]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [show encodeChunk [] = [] from rfl, List.reverse_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro rest acc S
        have hstep : tm.step
            ⟨some 1, (none, none),
              Function.update (Function.update S 1 acc) 0 (delimit (bitEncode (b :: y)) ++ rest)⟩ =
            some ⟨some 1, (none, none),
              Function.update (Function.update S 1 (b :: true :: acc)) 0
                (delimit (bitEncode y) ++ rest)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit_bitEncode_cons,
            List.cons_append, Function.update_self, List.head?_cons, List.tail_cons,
            beq_self_eq_true, cond_true, Option.getD_some, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih rest (b :: true :: acc) S
        have heq : false :: false :: (encodeChunk y).reverse ++ b :: true :: acc =
            false :: false :: (encodeChunk (b :: y)).reverse ++ acc := by
          simp [encodeChunk, List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadZ : ∀ (z acc : List Bool) (S : Fin 3 → List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), Function.update (Function.update S 1 acc) 0 (bitEncode z)⟩
        (some ⟨some 3, (none, none),
          Function.update (Function.update S 1 (z.reverse ++ acc)) 0 []⟩)
        (z.length + 1) := by
    intro z
    induction z with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode ([] : List Bool))⟩ =
            some ⟨some 3, (none, none), Function.update (Function.update S 1 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_idem]
          rfl
        rw [List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b z ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none),
              Function.update (Function.update S 1 acc) 0 (bitEncode (b :: z))⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 1 (b :: acc)) 0 (bitEncode z)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_cons,
            Function.update_self, List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (b :: acc) S
        have heq : z.reverse ++ b :: acc = (b :: z).reverse ++ acc := by simp
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 8
    outputsFun := fun t => by
      rcases t with ⟨x, y, z⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, y, z))) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0
              (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z))⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm, bitEncode, toEncoding]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairBits x (pairBits y z))) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 2 (pairBits x (pairBits y z))) 1 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hp1 := hreadX x (delimit (bitEncode y) ++ bitEncode z) [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hp2 := hreadY y (bitEncode z) (false :: false :: (encodeChunk x).reverse) (fun _ => [])
      have hp3 := hreadZ z
        (false :: false :: (encodeChunk y).reverse ++ false :: false :: (encodeChunk x).reverse)
        (fun _ => [])
      have hmid : Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 1
            (z.reverse ++
              (false :: false :: (encodeChunk y).reverse ++
                false :: false :: (encodeChunk x).reverse))) 0 [] =
          Function.update (Function.update (fun _ : Fin 3 => ([] : List Bool)) 2 []) 1
            (pairBits x (pairBits y z)).reverse := by
        funext k; fin_cases k <;> simp [pairBits, List.append_assoc]
      rw [hmid] at hp3
      have hp4 := evalsToInTime_revMove tm.m 1 2 (by decide) 3 none rfl
        (pairBits x (pairBits y z)).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
      have hchain := evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hlen : (bitEncode (x, y, z)).length =
          6 * x.length + 1 + (6 * y.length + 1 + 3 * z.length) := by
        change (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z)).length = _
        rw [List.length_append, List.length_append, length_delimit, length_delimit,
          bitEncode_listBool_length, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [pairBits_length, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hlen]
      omega }

/-- Transcoder from raw `w : List Bool` to
`bitEncode ((unpairBits w).1, (unpairBits (unpairBits w).2).1, (unpairBits (unpairBits w).2).2)`. -/
private noncomputable def triplePairBitsToTripleProdTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool × List Bool × List Bool → List Bool)
      (fun w => ((unpairBits w).1,
        (unpairBits (unpairBits w).2).1,
        (unpairBits (unpairBits w).2).2)) := by
  let tm : FinTM2 :=
    { K := Fin 5
      k₀ := 0
      k₁ := 4
      Γ := fun _ => Bool
      Λ := Fin 8
      main := 0
      σ := BoolState
      initialState := (none, none)
      m := fun
        | 0 => stmtUnpair 0 1 0 (some 1)
        | 1 => stmtRevMove 1 2 1 (some 2)
        | 2 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.push 3 (fun _ => true)
                      (.push 3 (fun v => v.1.getD false)
                        (.push 3 (fun _ => true)
                          (.push 3 (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => 2))))))))
                (.push 3 (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 3))))
        | 3 => stmtUnpair 0 1 3 (some 4)
        | 4 => stmtRevMove 1 2 4 (some 5)
        | 5 =>
            .pop 2 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.push 3 (fun _ => true)
                      (.push 3 (fun v => v.1.getD false)
                        (.push 3 (fun _ => true)
                          (.push 3 (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => 5))))))))
                (.push 3 (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => 6))))
        | 6 =>
            .pop 0 (fun _ o => (o, none))
              (.branch (fun v => v.1.isSome)
                (.push 3 (fun _ => true)
                  (.push 3 (fun v => v.1.getD false)
                    (.push 3 (fun _ => false)
                      (.load (fun _ => (none, none)) (.goto fun _ => 6)))))
                (.load (fun _ => (none, none)) (.goto fun _ => 7)))
        | 7 => stmtRevMove 3 4 7 none }
  have hencX : ∀ (x acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 x⟩
        (some ⟨some 3, (none, none),
          Function.update (Function.update S 3 ((delimit (bitEncode x)).reverse ++ acc)) 2 []⟩)
        (x.length + 1) := by
    intro x
    induction x with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 []⟩ =
            some ⟨some 3, (none, none),
              Function.update (Function.update S 3 (false :: acc)) 2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [delimit_bitEncode_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b x ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 2, (none, none), Function.update (Function.update S 3 acc) 2 (b :: x)⟩ =
            some ⟨some 2, (none, none),
              Function.update (Function.update S 3
                (false :: true :: b :: true :: true :: true :: acc)) 2 x⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) S
        have heq : (delimit (bitEncode x)).reverse ++
              false :: true :: b :: true :: true :: true :: acc =
            (delimit (bitEncode (b :: x))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hencY : ∀ (y acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 5, (none, none), Function.update (Function.update S 3 acc) 2 y⟩
        (some ⟨some 6, (none, none),
          Function.update (Function.update S 3 ((delimit (bitEncode y)).reverse ++ acc)) 2 []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 5, (none, none), Function.update (Function.update S 3 acc) 2 []⟩ =
            some ⟨some 6, (none, none),
              Function.update (Function.update S 3 (false :: acc)) 2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        rw [delimit_bitEncode_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 5, (none, none), Function.update (Function.update S 3 acc) 2 (b :: y)⟩ =
            some ⟨some 5, (none, none),
              Function.update (Function.update S 3
                (false :: true :: b :: true :: true :: true :: acc)) 2 y⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: true :: b :: true :: true :: true :: acc) S
        have heq : (delimit (bitEncode y)).reverse ++
              false :: true :: b :: true :: true :: true :: acc =
            (delimit (bitEncode (b :: y))).reverse ++ acc := by
          rw [delimit_bitEncode_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hencZ : ∀ (z acc : List Bool) (S : Fin 5 → List Bool),
      EvalsToInTime tm.step
        ⟨some 6, (none, none), Function.update (Function.update S 3 acc) 0 z⟩
        (some ⟨some 7, (none, none),
          Function.update (Function.update S 3 ((bitEncode z).reverse ++ acc)) 0 []⟩)
        (z.length + 1) := by
    intro z
    induction z with
    | nil =>
        intro acc S
        have hstep : tm.step
            ⟨some 6, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ =
            some ⟨some 7, (none, none), Function.update (Function.update S 3 acc) 0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Function.update_idem]
          rfl
        rw [bitEncode_listBool_nil, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b z ih =>
        intro acc S
        have hstep : tm.step
            ⟨some 6, (none, none), Function.update (Function.update S 3 acc) 0 (b :: z)⟩ =
            some ⟨some 6, (none, none),
              Function.update (Function.update S 3 (false :: b :: true :: acc)) 0 z⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, Function.update_self,
            List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons,
            Function.update_idem]
          congr 1; congr 1
          funext k; fin_cases k <;> simp
        have hrest := ih (false :: b :: true :: acc) S
        have heq : (bitEncode z).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: z)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 25 * Polynomial.X + Polynomial.C 12
    outputsFun := fun w => by
      let x := (unpairBits w).1
      let u := (unpairBits w).2
      let y := (unpairBits u).1
      let z := (unpairBits u).2
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun w) =
          ⟨some 0, (none, none),
            Function.update (Function.update (fun _ => []) 1 []) 0 w⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> simp [tm]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, y, z))) =
          ⟨none, (none, none),
            Function.update (Function.update (fun _ => []) 4 (bitEncode (x, y, z))) 3 []⟩ := by
        unfold haltList; congr 1; funext k; fin_cases k <;> simp [tm, x, y, z]
      have hp1 := evalsToInTime_unpair tm.m 0 1 (by decide) 0 (some 1) rfl w [] (fun _ => [])
      simp only [List.append_nil] at hp1
      have hm1 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 1 x.reverse) 0 u =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 u) 2 []) 1 x.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm1] at hp1
      have hp2 := evalsToInTime_revMove tm.m 1 2 (by decide) 1 (some 2) rfl x.reverse []
        (Function.update (fun _ => []) 0 u)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
      have hm2 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 u) 2 x) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 u) 3 []) 2 x := by
        funext k; fin_cases k <;> simp
      rw [hm2] at hp2
      have hp3 := hencX x [] (Function.update (fun _ => []) 0 u)
      simp only [List.append_nil] at hp3
      let encXRev := (delimit (bitEncode x)).reverse
      have hm3 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 u) 3 encXRev) 2 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 encXRev) 1 []) 0 u := by
        funext k; fin_cases k <;> simp
      rw [hm3] at hp3
      have hp4 := evalsToInTime_unpair tm.m 0 1 (by decide) 3 (some 4) rfl u []
        (Function.update (fun _ => []) 3 encXRev)
      simp only [List.append_nil] at hp4
      have hm4 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 encXRev) 1 y.reverse) 0 z =
          Function.update (Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 encXRev) 0 z) 2 []) 1 y.reverse := by
        funext k; fin_cases k <;> simp
      rw [hm4] at hp4
      have hp5 := evalsToInTime_revMove tm.m 1 2 (by decide) 4 (some 5) rfl y.reverse []
        (Function.update (Function.update (fun _ => []) 3 encXRev) 0 z)
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
      have hm5 : Function.update (Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 3 encXRev) 0 z) 2 y) 1 [] =
          Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 z) 3 encXRev) 2 y := by
        funext k; fin_cases k <;> simp
      rw [hm5] at hp5
      have hp6 := hencY y encXRev (Function.update (fun _ => []) 0 z)
      have hm6 : Function.update (Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 z)
            3 ((delimit (bitEncode y)).reverse ++ encXRev)) 2 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 ((delimit (bitEncode y)).reverse ++ encXRev)) 0 z := by
        funext k; fin_cases k <;> simp
      rw [hm6] at hp6
      have hp7 := hencZ z ((delimit (bitEncode y)).reverse ++ encXRev) (fun _ => [])
      have hm7 : Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool))
            3 ((bitEncode z).reverse ++ ((delimit (bitEncode y)).reverse ++ encXRev))) 0 [] =
          Function.update (Function.update (fun _ : Fin 5 => ([] : List Bool)) 4 [])
            3 (bitEncode (x, y, z)).reverse := by
        funext k; fin_cases k <;> simp [bitEncode, toEncoding, encXRev, List.append_assoc]
      rw [hm7] at hp7
      have hp8 := evalsToInTime_revMove tm.m 3 4 (by decide) 7 none rfl
        (bitEncode (x, y, z)).reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp8
      have hchain := evalsTrans (evalsTrans (evalsTrans (evalsTrans
        (evalsTrans (evalsTrans (evalsTrans hp1 hp2) hp3) hp4) hp5) hp6) hp7) hp8
      rw [← hinit, ← hhalt] at hchain
      refine evalsToInTime_mono hchain ?_
      have hx : x.length ≤ w.length := unpairBits_fst_length_le w
      have hu : u.length ≤ w.length := unpairBits_snd_length_le w
      have hy : y.length ≤ u.length := unpairBits_fst_length_le u
      have hz : z.length ≤ u.length := unpairBits_snd_length_le u
      have hblen : (bitEncode (x, y, z)).length =
          6 * x.length + 1 + (6 * y.length + 1 + 3 * z.length) := by
        change (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z)).length = _
        rw [List.length_append, List.length_append, length_delimit, length_delimit,
          bitEncode_listBool_length, bitEncode_listBool_length, bitEncode_listBool_length]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq, hblen]
      dsimp only [x, u, y, z] at hx hu hy hz ⊢
      omega }

private lemma isPolyTime_triple_to_nestedPairBits
    {V : List Bool × List Bool × List Bool → Bool} (hV : IsPolyTime V) :
    IsPolyTime (fun w : List Bool =>
      V ((unpairBits (unpairBits w).1).1,
         (unpairBits (unpairBits w).1).2,
         (unpairBits w).2)) := by
  obtain ⟨mV⟩ := hV
  have hRawRight : IsRawPolyLang (fun w : List Bool =>
      V ((unpairBits w).1,
         (unpairBits (unpairBits w).2).1,
         (unpairBits (unpairBits w).2).2)) :=
    TM2ComputableInPolyTime.comp triplePairBitsToTripleProdTM mV
  have hReassoc : IsRawPolyFun (fun w : List Bool =>
      pairBits (unpairBits (unpairBits w).1).1
        (pairBits (unpairBits (unpairBits w).1).2 (unpairBits w).2)) :=
    isRawPolyFun_pair
      (isRawPolyFun_comp isRawPolyFun_fst_unpair isRawPolyFun_fst_unpair)
      (isRawPolyFun_pair
        (isRawPolyFun_comp isRawPolyFun_snd_unpair isRawPolyFun_fst_unpair)
        isRawPolyFun_snd_unpair)
  have hRawLeft : IsRawPolyLang (fun w : List Bool =>
      V ((unpairBits (unpairBits w).1).1,
         (unpairBits (unpairBits w).1).2,
         (unpairBits w).2)) :=
    isRawPolyLang_congr (isRawPolyLang_comp hRawRight hReassoc) (fun w => by
      simp [unpairBits_pairBits])
  exact (isPolyTime_iff_isRawPolyLang _).mpr hRawLeft

private lemma isPolyTime_nestedPairBits_to_triple
    {V' : List Bool → Bool} (hV' : IsPolyTime V') :
    IsPolyTime (fun t : List Bool × List Bool × List Bool =>
      V' (pairBits (pairBits t.1 t.2.1) t.2.2)) := by
  have hRawV' : IsRawPolyLang V' := (isPolyTime_iff_isRawPolyLang V').mp hV'
  have hReassoc : IsRawPolyFun (fun w : List Bool =>
      pairBits (pairBits (unpairBits w).1 (unpairBits (unpairBits w).2).1)
        (unpairBits (unpairBits w).2).2) :=
    isRawPolyFun_pair
      (isRawPolyFun_pair isRawPolyFun_fst_unpair
        (isRawPolyFun_comp isRawPolyFun_fst_unpair isRawPolyFun_snd_unpair))
      (isRawPolyFun_comp isRawPolyFun_snd_unpair isRawPolyFun_snd_unpair)
  obtain ⟨mComp⟩ := isRawPolyLang_comp hRawV' hReassoc
  obtain ⟨mFull⟩ := TM2ComputableInPolyTime.comp tripleProdToTriplePairBitsTM mComp
  have hFunEq : (fun t : List Bool × List Bool × List Bool =>
        V' (pairBits (pairBits t.1 t.2.1) t.2.2)) =
      (fun w => V' (pairBits (pairBits (unpairBits w).1 (unpairBits (unpairBits w).2).1)
        (unpairBits (unpairBits w).2).2)) ∘
      (fun t : List Bool × List Bool × List Bool => pairBits t.1 (pairBits t.2.1 t.2.2)) := by
    funext ⟨x, y, z⟩
    simp [unpairBits_pairBits]
  rw [hFunEq]
  exact ⟨mFull⟩

/-- Bridge: concrete triple-verifier `InPi2` implies membership in `PiP concretePolyPredClass 2`. -/
private theorem pi2_of_inPi2 (L : DecisionProblem)
    (hPi : ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∀ y : List Bool, y.length ≤ p.eval x.length →
          ∃ z : List Bool, z.length ≤ q.eval x.length ∧ V (x, y, z) = true) :
    L ∈ PiP concretePolyPredClass 2 := by
  rcases hPi with ⟨p, q, V, hV, hSpec⟩
  let C := concretePolyPredClass
  have hV_lang : (fun w : List Bool =>
      V ((unpairBits (unpairBits w).1).1,
         (unpairBits (unpairBits w).1).2,
         (unpairBits w).2)) ∈ C.langs :=
    isPolyTime_triple_to_nestedPairBits hV
  let wX : List Bool → List Bool := fun w => (unpairBits (unpairBits w).1).1
  let wZ : List Bool → List Bool := fun w => (unpairBits w).2
  have hwX : wX ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have hwZ : wZ ∈ C.funs := C.snd_unpair_fun
  let V' : List Bool → Bool := fun w =>
    decide ((wZ w).length ≤ q.eval (wX w).length) &&
      V ((unpairBits (unpairBits w).1).1,
         (unpairBits (unpairBits w).1).2,
         (unpairBits w).2)
  have hV' : V' ∈ C.langs := C.and_mem (C.len_le_poly_mem q hwZ hwX) hV_lang
  let R : List Bool → Bool := fun u =>
    decide (∃ len : Fin (q.eval (unpairBits u).1.length + 1),
      ∃ zVec : Fin len.1 → Bool,
        V ((unpairBits u).1, (unpairBits u).2, List.ofFn zVec) = true)
  have hR_Sig1 : R ∈ SigmaP C 1 := by
    refine ⟨q, V', hV', fun u => ?_⟩
    simp only [R, V', wX, wZ, unpairBits_pairBits, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨len, zVec, hVz⟩
      refine ⟨List.ofFn zVec, ?_, ?_, hVz⟩
      · have h1 : (List.ofFn zVec).length ≤ q.eval (unpairBits u).1.length := by
          simp; omega
        exact le_trans h1
          (ComplexityTheory.PolynomialHierarchy.poly_eval_mono q (unpairBits_fst_length_le u))
      · simp; omega
    · rintro ⟨z, _, hzQ, hVz⟩
      refine ⟨⟨z.length, Nat.lt_succ_of_le hzQ⟩, listToVec z.length z, ?_⟩
      simpa [ofFn_listToVec z rfl] using hVz
  refine ⟨p, R, hR_Sig1, fun x => ?_⟩
  rw [hSpec x]
  constructor
  · intro hall y hy
    rcases hall y hy with ⟨z, hzQ, hVz⟩
    have hU : (unpairBits (pairBits x y)).1 = x := by simp [unpairBits_pairBits]
    dsimp only [R]
    rw [decide_eq_true_eq]
    refine ⟨⟨z.length, by rw [hU]; exact Nat.lt_succ_of_le hzQ⟩, listToVec z.length z, ?_⟩
    simpa [unpairBits_pairBits, ofFn_listToVec z rfl] using hVz
  · intro hall y hy
    have hRxy := hall y hy
    have hU : (unpairBits (pairBits x y)).1 = x := by simp [unpairBits_pairBits]
    dsimp only [R] at hRxy
    rw [decide_eq_true_eq] at hRxy
    rcases hRxy with ⟨len, zVec, hVz⟩
    have hLen : len.1 ≤ q.eval x.length := by
      have hEqQ : q.eval (unpairBits (pairBits x y)).1.length = q.eval x.length := by rw [hU]
      have hLt := len.2
      omega
    refine ⟨List.ofFn zVec, by simp; omega, ?_⟩
    simpa [unpairBits_pairBits] using hVz

/-- Bridge: membership in `SigmaP concretePolyPredClass 2` implies concrete triple-verifier `InSigma2`. -/
private theorem inSigma2_of_sigma2 (L : DecisionProblem)
    (hSig : L ∈ SigmaP concretePolyPredClass 2) :
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true := by
  let C := concretePolyPredClass
  rcases hSig with ⟨p₁, R, ⟨p₂, V', hV', hSpecR⟩, hSpecL⟩
  let q : Polynomial ℕ := p₂.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁)
  let Vguarded : List Bool → Bool := fun w =>
    complLang (fun w => decide ((unpairBits w).2.length ≤ p₂.eval (unpairBits w).1.length)) w || V' w
  have hVguarded : Vguarded ∈ C.langs :=
    C.or_mem (C.not_mem (C.len_le_poly_mem p₂ C.snd_unpair_fun C.fst_unpair_fun)) hV'
  let V : List Bool × List Bool × List Bool → Bool := fun t =>
    Vguarded (pairBits (pairBits t.1 t.2.1) t.2.2)
  have hV : IsPolyTime V := isPolyTime_nestedPairBits_to_triple hVguarded
  refine ⟨p₁, q, V, hV, fun x => ?_⟩
  rw [hSpecL x]
  constructor
  · rintro ⟨y, hy, hRxy⟩
    refine ⟨y, hy, fun z _ => ?_⟩
    have hAllZ := (hSpecR (pairBits x y)).mp hRxy
    dsimp only [V, Vguarded, complLang]
    simp only [unpairBits_pairBits, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases hz : z.length ≤ p₂.eval (pairBits x y).length
    · exact Or.inr (hAllZ z hz)
    · exact Or.inl hz
  · rintro ⟨y, hy, hAllZ⟩
    refine ⟨y, hy, (hSpecR (pairBits x y)).mpr (fun z hz => ?_)⟩
    have hPairLen : (pairBits x y).length ≤ 2 * x.length + 2 + p₁.eval x.length := by
      rw [pairBits_length]; omega
    have hzQ : z.length ≤ q.eval x.length := by
      refine le_trans hz ?_
      dsimp only [q]
      rw [Polynomial.eval_comp]
      have hEval : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁).eval x.length =
          2 * x.length + 2 + p₁.eval x.length := by
        simp [Polynomial.eval_add, Polynomial.eval_mul]
      rw [hEval]
      exact ComplexityTheory.PolynomialHierarchy.poly_eval_mono p₂ hPairLen
    have hVtrue := hAllZ z hzQ
    dsimp only [V, Vguarded, complLang] at hVtrue
    simp only [unpairBits_pairBits, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hVtrue
    rcases hVtrue with hNot | hOk
    · exact False.elim (hNot hz)
    · exact hOk

/-! ### Direct Bridge: `R6` Binary-Gate Circuits → `PHCircuit` (`HasPolyCircuits`) -/

private abbrev R6Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ

private def r6Valid (n : ℕ) (c : R6Circuit) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

private def r6Wires (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

private def r6Run (c : R6Circuit) (x : List Bool) : Bool :=
  (r6Wires c.1 x)[c.2]?.getD false

private lemma r6Wires_length (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    (r6Wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [r6Wires]
  | cons g gs ih =>
      simp only [r6Wires, List.foldl_cons] at ih ⊢
      rw [ih]
      simp; omega

private lemma r6Wires_append (gs₁ gs₂ : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    r6Wires (gs₁ ++ gs₂) x = r6Wires gs₂ (r6Wires gs₁ x) := by
  simp [r6Wires, List.foldl_append]

private lemma r6Wires_take_succ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool)
    (m : ℕ) (hm : m < gs.length) :
    r6Wires (gs.take (m + 1)) x =
      r6Wires (gs.take m) x ++
        [gs[m].1 ((r6Wires (gs.take m) x)[gs[m].2.1]?.getD false)
                 ((r6Wires (gs.take m) x)[gs[m].2.2]?.getD false)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, r6Wires_append]
  rfl

private def r6Phi (n w : ℕ) : ℕ :=
  if w < n then w else n + 9 * (w - n) + 8

private lemma r6Phi_lt (n k w : ℕ) (hw : w < n + k) : r6Phi n w < n + 9 * k := by
  unfold r6Phi
  split_ifs <;> omega

private lemma bool_dnf (f : Bool → Bool → Bool) (a b : Bool) :
    (((if f false false then !a && !b else false) ||
      (if f false true  then !a && b  else false)) ||
     ((if f true  false then a && !b  else false) ||
      (if f true  true  then a && b   else false))) = f a b := by
  cases a <;> cases b
  · cases f false false <;> simp
  · cases f false true <;> simp
  · cases f true false <;> simp
  · cases f true true <;> simp

private def r6Gates (n S : ℕ) (c : R6Circuit) (hcValid : r6Valid n c) (k : Fin S) :
    PHGate (n + k.1) :=
  let q := k.1 / 9
  let r := k.1 % 9
  if hq : q < c.1.length then
    let g := c.1[q]
    have hg := hcValid.2 q hq
    have huLt : r6Phi n g.2.1 < n + k.1 := by
      have := r6Phi_lt n q g.2.1 hg.1; omega
    have hvLt : r6Phi n g.2.2 < n + k.1 := by
      have := r6Phi_lt n q g.2.2 hg.2; omega
    let u : Fin (n + k.1) := ⟨r6Phi n g.2.1, huLt⟩
    let v : Fin (n + k.1) := ⟨r6Phi n g.2.2, hvLt⟩
    if hr0 : r = 0 then .not u
    else if hr1 : r = 1 then .not v
    else if hr2 : r = 2 then
      if g.1 false false then .and ⟨n + 9 * q, by omega⟩ ⟨n + 9 * q + 1, by omega⟩ else .const false
    else if hr3 : r = 3 then
      if g.1 false true then .and ⟨n + 9 * q, by omega⟩ v else .const false
    else if hr4 : r = 4 then
      if g.1 true false then .and u ⟨n + 9 * q + 1, by omega⟩ else .const false
    else if hr5 : r = 5 then
      if g.1 true true then .and u v else .const false
    else if hr6 : r = 6 then
      .or ⟨n + 9 * q + 2, by omega⟩ ⟨n + 9 * q + 3, by omega⟩
    else if hr7 : r = 7 then
      .or ⟨n + 9 * q + 4, by omega⟩ ⟨n + 9 * q + 5, by omega⟩
    else
      .or ⟨n + 9 * q + 6, by omega⟩ ⟨n + 9 * q + 7, by omega⟩
  else
    .const false

private lemma r6Gates_eval_block (n S : ℕ) (c : R6Circuit) (hcValid : r6Valid n c)
    (x : Fin n → Bool) (m : ℕ) (hmLt : m < c.1.length) (h9m1 : 9 * (m + 1) ≤ S)
    (a b : Bool)
    (ha0 : evalWires (r6Gates n S c hcValid) x (9 * m) (by omega)
      ⟨r6Phi n c.1[m].2.1, r6Phi_lt n m c.1[m].2.1 (hcValid.2 m hmLt).1⟩ = a)
    (hb0 : evalWires (r6Gates n S c hcValid) x (9 * m) (by omega)
      ⟨r6Phi n c.1[m].2.2, r6Phi_lt n m c.1[m].2.2 (hcValid.2 m hmLt).2⟩ = b) :
    evalWires (r6Gates n S c hcValid) x (9 * (m + 1)) h9m1 ⟨n + 9 * m + 8, by omega⟩ =
      c.1[m].1 a b := by
  let gates := r6Gates n S c hcValid
  have hg := hcValid.2 m hmLt
  have haAt : ∀ (t : ℕ) (ht1 : 9 * m ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨r6Phi n c.1[m].2.1, by have := r6Phi_lt n m c.1[m].2.1 hg.1; omega⟩ = a :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨r6Phi n c.1[m].2.1, r6Phi_lt n m c.1[m].2.1 hg.1⟩).trans ha0
  have hbAt : ∀ (t : ℕ) (ht1 : 9 * m ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨r6Phi n c.1[m].2.2, by have := r6Phi_lt n m c.1[m].2.2 hg.2; omega⟩ = b :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨r6Phi n c.1[m].2.2, r6Phi_lt n m c.1[m].2.2 hg.2⟩).trans hb0
  have hStepEval : ∀ (r : ℕ) (hr : r < 9),
      evalWires gates x (9 * m + r + 1) (by omega) ⟨n + 9 * m + r, by omega⟩ =
        evalGate (evalWires gates x (9 * m + r) (by omega))
          (r6Gates n S c hcValid ⟨9 * m + r, by omega⟩) := by
    intro r hr
    have hFin : (⟨n + 9 * m + r, by omega⟩ : Fin (n + (9 * m + r + 1))) =
        ⟨n + (9 * m + r), by omega⟩ := Fin.ext (Nat.add_assoc n (9 * m) r)
    rw [hFin]
    exact evalWires_gate gates x (by omega : 9 * m + r + 1 ≤ S) ⟨9 * m + r, by omega⟩
  have hw0 : evalWires gates x (9 * m + 1) (by omega) ⟨n + 9 * m, by omega⟩ = !a := by
    have h := evalWires_gate gates x (by omega : 9 * m + 1 ≤ S) ⟨9 * m, by omega⟩
    rw [h]
    change evalGate (evalWires gates x (9 * m) (by omega)) (r6Gates n S c hcValid ⟨9 * m, by omega⟩) = !a
    unfold r6Gates
    have hq : (9 * m) / 9 = m := by omega
    have hr : (9 * m) % 9 = 0 := by omega
    simp only [hq, hr, dif_pos hmLt, ↓reduceDIte, evalGate]
    exact congrArg (! ·) (haAt (9 * m) le_rfl (by omega))
  have hw0At : ∀ (t : ℕ) (ht1 : 9 * m + 1 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m, by omega⟩ = !a :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m, by omega⟩).trans hw0
  have hw1 : evalWires gates x (9 * m + 2) (by omega) ⟨n + 9 * m + 1, by omega⟩ = !b := by
    have h := hStepEval 1 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 1) / 9 = m := by omega
    have hr : (9 * m + 1) % 9 = 1 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(1 = 0) by omega, ↓reduceDIte, evalGate]
    exact congrArg (! ·) (hbAt (9 * m + 1) (by omega) (by omega))
  have hw1At : ∀ (t : ℕ) (ht1 : 9 * m + 2 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 1, by omega⟩ = !b :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 1, by omega⟩).trans hw1
  have hw2 : evalWires gates x (9 * m + 3) (by omega) ⟨n + 9 * m + 2, by omega⟩ =
      if c.1[m].1 false false then !a && !b else false := by
    have h := hStepEval 2 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 2) / 9 = m := by omega
    have hr : (9 * m + 2) % 9 = 2 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceDIte]
    by_cases hf : c.1[m].1 false false = true
    · simp only [hf, ↓reduceIte, evalGate]
      rw [hw0At (9 * m + 2) (by omega) (by omega), hw1At (9 * m + 2) (by omega) (by omega)]
    · simp only [if_neg hf, evalGate]
  have hw2At : ∀ (t : ℕ) (ht1 : 9 * m + 3 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 2, by omega⟩ =
      if c.1[m].1 false false then !a && !b else false :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 2, by omega⟩).trans hw2
  have hw3 : evalWires gates x (9 * m + 4) (by omega) ⟨n + 9 * m + 3, by omega⟩ =
      if c.1[m].1 false true then !a && b else false := by
    have h := hStepEval 3 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 3) / 9 = m := by omega
    have hr : (9 * m + 3) % 9 = 3 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega,
      show ¬(3 = 2) by omega, ↓reduceDIte]
    by_cases hf : c.1[m].1 false true = true
    · simp only [hf, ↓reduceIte, evalGate]
      rw [hw0At (9 * m + 3) (by omega) (by omega), hbAt (9 * m + 3) (by omega) (by omega)]
    · simp only [if_neg hf, evalGate]
  have hw3At : ∀ (t : ℕ) (ht1 : 9 * m + 4 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 3, by omega⟩ =
      if c.1[m].1 false true then !a && b else false :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 3, by omega⟩).trans hw3
  have hw4 : evalWires gates x (9 * m + 5) (by omega) ⟨n + 9 * m + 4, by omega⟩ =
      if c.1[m].1 true false then a && !b else false := by
    have h := hStepEval 4 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 4) / 9 = m := by omega
    have hr : (9 * m + 4) % 9 = 4 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(4 = 0) by omega, show ¬(4 = 1) by omega,
      show ¬(4 = 2) by omega, show ¬(4 = 3) by omega, ↓reduceDIte]
    by_cases hf : c.1[m].1 true false = true
    · simp only [hf, ↓reduceIte, evalGate]
      rw [haAt (9 * m + 4) (by omega) (by omega), hw1At (9 * m + 4) (by omega) (by omega)]
    · simp only [if_neg hf, evalGate]
  have hw4At : ∀ (t : ℕ) (ht1 : 9 * m + 5 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 4, by omega⟩ =
      if c.1[m].1 true false then a && !b else false :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 4, by omega⟩).trans hw4
  have hw5 : evalWires gates x (9 * m + 6) (by omega) ⟨n + 9 * m + 5, by omega⟩ =
      if c.1[m].1 true true then a && b else false := by
    have h := hStepEval 5 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 5) / 9 = m := by omega
    have hr : (9 * m + 5) % 9 = 5 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(5 = 0) by omega, show ¬(5 = 1) by omega,
      show ¬(5 = 2) by omega, show ¬(5 = 3) by omega, show ¬(5 = 4) by omega, ↓reduceDIte]
    by_cases hf : c.1[m].1 true true = true
    · simp only [hf, ↓reduceIte, evalGate]
      rw [haAt (9 * m + 5) (by omega) (by omega), hbAt (9 * m + 5) (by omega) (by omega)]
    · simp only [if_neg hf, evalGate]
  have hw5At : ∀ (t : ℕ) (ht1 : 9 * m + 6 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 5, by omega⟩ =
      if c.1[m].1 true true then a && b else false :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 5, by omega⟩).trans hw5
  have hw6 : evalWires gates x (9 * m + 7) (by omega) ⟨n + 9 * m + 6, by omega⟩ =
      ((if c.1[m].1 false false then !a && !b else false) ||
       (if c.1[m].1 false true then !a && b else false)) := by
    have h := hStepEval 6 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 6) / 9 = m := by omega
    have hr : (9 * m + 6) % 9 = 6 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(6 = 0) by omega, show ¬(6 = 1) by omega,
      show ¬(6 = 2) by omega, show ¬(6 = 3) by omega, show ¬(6 = 4) by omega,
      show ¬(6 = 5) by omega, ↓reduceDIte, evalGate]
    rw [hw2At (9 * m + 6) (by omega) (by omega), hw3At (9 * m + 6) (by omega) (by omega)]
  have hw6At : ∀ (t : ℕ) (ht1 : 9 * m + 7 ≤ t) (ht2 : t ≤ S),
      evalWires gates x t ht2 ⟨n + 9 * m + 6, by omega⟩ =
      ((if c.1[m].1 false false then !a && !b else false) ||
       (if c.1[m].1 false true then !a && b else false)) :=
    fun t ht1 ht2 => (evalWires_lt gates x ht1 ht2 ⟨n + 9 * m + 6, by omega⟩).trans hw6
  have hw7 : evalWires gates x (9 * m + 8) (by omega) ⟨n + 9 * m + 7, by omega⟩ =
      ((if c.1[m].1 true false then a && !b else false) ||
       (if c.1[m].1 true true then a && b else false)) := by
    have h := hStepEval 7 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 7) / 9 = m := by omega
    have hr : (9 * m + 7) % 9 = 7 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(7 = 0) by omega, show ¬(7 = 1) by omega,
      show ¬(7 = 2) by omega, show ¬(7 = 3) by omega, show ¬(7 = 4) by omega,
      show ¬(7 = 5) by omega, show ¬(7 = 6) by omega, ↓reduceDIte, evalGate]
    rw [hw4At (9 * m + 7) (by omega) (by omega), hw5At (9 * m + 7) (by omega) (by omega)]
  have hw8 : evalWires gates x (9 * m + 9) (by omega) ⟨n + 9 * m + 8, by omega⟩ = c.1[m].1 a b := by
    have h := hStepEval 8 (by omega)
    rw [h]
    unfold r6Gates
    have hq : (9 * m + 8) / 9 = m := by omega
    have hr : (9 * m + 8) % 9 = 8 := by omega
    simp only [hq, hr, dif_pos hmLt, show ¬(8 = 0) by omega, show ¬(8 = 1) by omega,
      show ¬(8 = 2) by omega, show ¬(8 = 3) by omega, show ¬(8 = 4) by omega,
      show ¬(8 = 5) by omega, show ¬(8 = 6) by omega, show ¬(8 = 7) by omega, ↓reduceDIte,
      evalGate]
    rw [hw6At (9 * m + 8) (by omega) (by omega), hw7]
    exact bool_dnf c.1[m].1 a b
  have hStep9 : evalWires gates x (9 * (m + 1)) h9m1 ⟨n + 9 * m + 8, by omega⟩ =
      evalWires gates x (9 * m + 9) (by omega) ⟨n + 9 * m + 8, by omega⟩ :=
    evalWires_lt gates x (by omega : 9 * m + 9 ≤ 9 * (m + 1)) h9m1 ⟨n + 9 * m + 8, by omega⟩
  exact hStep9.trans hw8

private lemma hasPolyCircuits_of_r6Circuits (L : DecisionProblem)
    (hR6 : ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : R6Circuit, r6Valid n c ∧ c.1.length ≤ A * (n + 1) ^ d ∧
        ∀ x : List Bool, x.length = n → r6Run c x = L x) :
    HasPolyCircuits L := by
  rcases hR6 with ⟨A, d, hCirc⟩
  let sPoly : Polynomial ℕ :=
    Polynomial.C (9 * A) * (Polynomial.X + Polynomial.C 1) ^ d + Polynomial.C 1
  refine ⟨sPoly, fun n => ?_⟩
  have hSval : sPoly.eval n = 9 * (A * (n + 1) ^ d) + 1 := by
    simp [sPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Nat.mul_assoc]
  by_cases hn : n = 0
  · subst hn
    let c0 : PHCircuit 0 (sPoly.eval 0) :=
      { gates := fun _ => .const (L [])
        out := ⟨0, by omega⟩ }
    refine ⟨c0, fun x => ?_⟩
    have hxNil : List.ofFn x = [] := by simp
    rw [hxNil]
    dsimp only [PHCircuit.eval]
    have hLift := evalWires_lt c0.gates x (by omega : 1 ≤ sPoly.eval 0) le_rfl ⟨0, by omega⟩
    have hGate0 := evalWires_gate c0.gates x (by omega : 1 ≤ sPoly.eval 0) ⟨0, by omega⟩
    simpa [c0, evalGate] using hLift.trans hGate0
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨c, hcValid, hcLen, hcRuns⟩ := hCirc n hnPos
    have h9m : 9 * c.1.length ≤ sPoly.eval n := by
      have hMul := Nat.mul_le_mul_left 9 hcLen
      omega
    let gates := r6Gates n (sPoly.eval n) c hcValid
    have hOutLt : r6Phi n c.2 < n + sPoly.eval n :=
      lt_of_lt_of_le (r6Phi_lt n c.1.length c.2 hcValid.1) (by omega)
    let cPH : PHCircuit n (sPoly.eval n) :=
      { gates := gates
        out := ⟨r6Phi n c.2, hOutLt⟩ }
    refine ⟨cPH, fun x => ?_⟩
    have hInv : ∀ (m : ℕ) (hm : m ≤ c.1.length),
        ∀ (j : ℕ) (hj : j < n + m),
          evalWires gates x (9 * m) (by omega)
            ⟨r6Phi n j, r6Phi_lt n m j hj⟩ =
          (r6Wires (c.1.take m) (List.ofFn x))[j]?.getD false := by
      intro m
      induction m with
      | zero =>
          intro _ j hj
          have hjn : j < n := by omega
          have hPhiEq : r6Phi n j = j := by simp [r6Phi, hjn]
          have hIn := evalWires_input gates x (by omega : 0 ≤ sPoly.eval n) ⟨j, hjn⟩
          have hFin : (⟨r6Phi n j, r6Phi_lt n 0 j hj⟩ : Fin (n + 9 * 0)) =
              ⟨j, by omega⟩ := Fin.ext hPhiEq
          rw [hFin, hIn]
          simp [r6Wires, hjn]
      | succ m ih =>
          intro hm j hj
          have hmLt : m < c.1.length := by omega
          rw [r6Wires_take_succ c.1 (List.ofFn x) m hmLt]
          have hWlen : (r6Wires (c.1.take m) (List.ofFn x)).length = n + m := by
            rw [r6Wires_length, List.length_ofFn, List.length_take]; omega
          by_cases hjm : j < n + m
          · have hStep := evalWires_lt gates x (by omega : 9 * m ≤ 9 * (m + 1)) (by omega)
              ⟨r6Phi n j, r6Phi_lt n m j hjm⟩
            have hFin : (⟨r6Phi n j, r6Phi_lt n (m + 1) j hj⟩ : Fin (n + 9 * (m + 1))) =
                ⟨(⟨r6Phi n j, r6Phi_lt n m j hjm⟩ : Fin (n + 9 * m)).1, by
                  have := r6Phi_lt n m j hjm; omega⟩ := rfl
            rw [hFin, hStep, ih (by omega) j hjm]
            rw [List.getElem?_append_left (by omega)]
          · have hjEq : j = n + m := by omega
            subst hjEq
            have hRhs : (r6Wires (c.1.take m) (List.ofFn x) ++
                [c.1[m].1 ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.1]?.getD false)
                          ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.2]?.getD false)])[n + m]?.getD false =
                c.1[m].1 ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.1]?.getD false)
                         ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.2]?.getD false) := by
              rw [List.getElem?_append_right (by omega), hWlen, Nat.sub_self]
              rfl
            rw [hRhs]
            have hg := hcValid.2 m hmLt
            have hPhiNM : r6Phi n (n + m) = n + 9 * m + 8 := by
              unfold r6Phi
              simp only [show ¬(n + m < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            have hFinGoal : (⟨r6Phi n (n + m), r6Phi_lt n (m + 1) (n + m) hj⟩ : Fin (n + 9 * (m + 1))) =
                ⟨n + 9 * m + 8, by omega⟩ := Fin.ext hPhiNM
            rw [hFinGoal]
            exact r6Gates_eval_block n (sPoly.eval n) c hcValid x m hmLt (by omega)
              ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.1]?.getD false)
              ((r6Wires (c.1.take m) (List.ofFn x))[c.1[m].2.2]?.getD false)
              (ih (by omega) c.1[m].2.1 hg.1)
              (ih (by omega) c.1[m].2.2 hg.2)
    dsimp only [PHCircuit.eval, cPH]
    have hLift := evalWires_lt gates x h9m le_rfl ⟨r6Phi n c.2, r6Phi_lt n c.1.length c.2 hcValid.1⟩
    rw [hLift, hInv c.1.length le_rfl c.2 hcValid.1, List.take_length]
    exact hcRuns (List.ofFn x) (List.length_ofFn)

end KarpLiptonBridges

end ComplexityTheory.ConcretePolynomialHierarchy

/-- **Concrete Karp–Lipton Theorem (`OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1.H1`):**
If every language in `NP` has polynomial-size binary-gate circuits (for all `n > 0`),
then `Π₂ᵖ ⊆ Σ₂ᵖ` for the concrete `FinTM2` Polynomial Hierarchy. -/
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1.H1 := by
  intro hNPPPoly L hPi2
  have hNP_HasCirc :
      ComplexityTheory.PolynomialHierarchy.SigmaP
        ComplexityTheory.ConcretePolynomialHierarchy.concretePolyPredClass 1 ⊆
      ComplexityTheory.PolynomialHierarchy.HasPolyCircuits := by
    intro M hM
    have hM_NP : M ∈ ComplexityTheory.NP := by
      rw [← ComplexityTheory.ConcretePolynomialHierarchy.concreteSigmaP_one_eq_NP]
      exact hM
    exact ComplexityTheory.ConcretePolynomialHierarchy.hasPolyCircuits_of_r6Circuits M (hNPPPoly M hM_NP)
  have hL_Pi2 : L ∈ ComplexityTheory.PolynomialHierarchy.PiP
      ComplexityTheory.ConcretePolynomialHierarchy.concretePolyPredClass 2 :=
    ComplexityTheory.ConcretePolynomialHierarchy.pi2_of_inPi2 L hPi2
  have hL_Sig2 : L ∈ ComplexityTheory.PolynomialHierarchy.SigmaP
      ComplexityTheory.ConcretePolynomialHierarchy.concretePolyPredClass 2 :=
    ComplexityTheory.PolynomialHierarchy.karp_lipton_pi2_subset_sigma2
      ComplexityTheory.ConcretePolynomialHierarchy.concretePolyPredClass hNP_HasCirc hL_Pi2
  exact ComplexityTheory.ConcretePolynomialHierarchy.inSigma2_of_sigma2 L hL_Sig2
