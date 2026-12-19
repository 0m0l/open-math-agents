import OMAReductions.R_ComplexityTheory_P_ne_NP_R3

/-!
# Gap-MCSP Hardness Magnification Upper Bound under `NP ⊆ P/poly` (`R3.H2`)

This file proves `OMA.R_ComplexityTheory_P_ne_NP_R3.H2`: assuming every `NP` decision problem has
polynomial-size `B₂` Boolean circuits, there exists `q₀ ≥ 2` such that for every `q ≥ q₀`, there
exists `m₀ ≥ 1` such that for every `m ≥ m₀` (with `n = q * m` and input length `N = 2 ^ n`),
there is a valid `B₂` circuit of size `g` satisfying `g ^ 10 ≤ 2 ^ (11 * n)` that accepts every
truth table of `B₂` circuit size `≤ 2 ^ m / (10 * n)` and rejects every truth table having no
`B₂` circuit of size `≤ 2 ^ m`.

In fact, the constructed circuit decides exact `MCSP[2 ^ m]` via non-uniform streaming synthesis
(`Σ₂ᵖ ⊆ P/poly` from `NP ⊆ P/poly`):
1. `L_disagree ∈ NP`: decides whether two fixed-length `B₂` circuit encodings disagree on some
   big-endian input `i < j`. Negating a poly-size `B₂` circuit for `L_disagree` gives an explicit
   agreement circuit `C_agree` of size `poly(2 ^ m, n)`.
2. `L_ext_circ ∈ NP`: given an explicit agreement circuit `C_agree`, a current circuit `c`, an
   index `j`, target bit `b`, and prefix `pf`, decides whether there exists a circuit `w` extending
   `pf` that agrees with `c` on all `i < j` (verified by simulating `C_agree`) and outputs `b` on `j`.
3. Chaining `2 ^ n` streaming steps—each performing bit-by-bit prefix search via poly-size circuits
   for `L_ext_circ` with `C_agree` hardwired—yields a valid `B₂` circuit of size
   `2 + 2 ^ n * poly(2 ^ m, n)` satisfying `g ^ 10 ≤ 2 ^ (11 * n)` for all `q ≥ q₀` and `m ≥ m₀`.

The `FinTM2` subroutine-embedding engine and poly-time combinators in Sections 1–3 reuse the
Apache-2.0 library from `ComplexityTheory.P_ne_NP.R5.H1` in this repository.
-/

open BitstringEncoding Computability ComplexityTheory StateTransition Turing

namespace R3H2

/- ## Section 1: `FinTM2` Subroutine Embedding and Composition Engine -/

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

/- ### Universal Subroutine Frame Theorem -/

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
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

def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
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
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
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
      simp only [Function.iterate_zero_apply] at h; cases h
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
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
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

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf; obtain ⟨m2⟩ := hg; exact tm2_comp_bool m1 m2

theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Bool, initialState := false,
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b) (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1, evals_in_steps := by cases b <;> rfl, steps_le_m := by simp } }⟩

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            mkS, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            hupd0, hupd1]; rfl
        have hrest := ih rest (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest; exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ = some ⟨some 2, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 1, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]; rfl
        exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
        have hrest := ih (b :: acc)
        have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev_eq] at hrest; exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (List.map id (bitEncode p.1)) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
            some ⟨none, none, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, List.head?_cons, List.tail_cons]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
            some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]; rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (List.map id (bitEncode p.2)) = _; rw [List.map_id]; rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Polynomial.X.eval (bitEncode p).length := by
        simp only [Polynomial.eval_X]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [List.length_append, length_delimit]; omega
      exact evalsToInTime_mono hrun hbound }⟩

theorem isPolyTime_compl {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  have heq : Lᶜ = Bool.not ∘ L := by funext x; rfl
  rw [P, Set.mem_ofPred_eq, heq]
  exact isPolyTime_comp hL isPolyTime_not

end Composition

end TM2Engine

/- ## Section 2: Poly-Time Combinator Library & Leaf Primitives -/

section Combinators

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
lemma length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bitEncode_listBool_cons]; simp only [List.length_cons, ih]; omega
lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [bitEncode_listBool_cons, ih]
lemma bitEncode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair_eq, List.length_append, length_delimit]

private def delimitAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: l, acc => true :: b :: delimitAux l acc

private lemma delimitAux_false (l acc : List Bool) :
    delimitAux l (false :: acc) = delimit l ++ acc := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitAux, delimit, ih]

private lemma delimitAux_snoc (l : List Bool) (b : Bool) (acc : List Bool) :
    delimitAux (l ++ [b]) acc = delimitAux l (true :: b :: acc) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [delimitAux, ih]

private def pushConstStmt : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push () (fun _ => b) (pushConstStmt bs)

private lemma stepAux_pushConstStmt (l acc : List Bool) (v : Option Bool) :
    TM2.stepAux (pushConstStmt l) v (fun _ => acc) =
      ⟨none, none, fun _ => l.reverse ++ acc⟩ := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      simp only [pushConstStmt, TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => acc) () (b :: acc) = fun _ => b :: acc := by
        funext ⟨⟩; rfl
      rw [hupd, ih (b :: acc)]
      simp

/-- Constant functions are computable in linear (hence polynomial) time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (pushConstStmt (bitEncode c).reverse)) }
  have hrun : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some (), none, fun _ => l⟩
        (some ⟨none, none, fun _ => bitEncode c⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => bitEncode c⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = fun _ => [] := by
            funext ⟨⟩; rfl
          erw [hupd, stepAux_pushConstStmt]; simp; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hstep : tm.step ⟨some (), none, fun _ => b :: l⟩ =
            some ⟨some (), none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun a => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode a).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some (), none, fun _ => bitEncode a⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c)) =
          ⟨none, none, fun _ => bitEncode c⟩ := by
        change haltList tm (List.map id (bitEncode c)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      exact evalsToInTime_mono (hrun (bitEncode a)) (by simp) }⟩

/-- Diagonal duplication `x ↦ (x, x)` is computable in linear time. -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => (x, x)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 2))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l a1 a2 : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l a1 a2 []⟩
        (some ⟨some 1, none, mkS [] (l.reverse ++ a1) (l.reverse ++ a2) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS [] a1 a2 []⟩ = some ⟨some 1, none, mkS [] a1 a2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS (b :: l) a1 a2 []⟩ =
            some ⟨some 0, none, mkS l (b :: a1) (b :: a2) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1, h2]; rfl
        have hr := ih (b :: a1) (b :: a2)
        have he1 : l.reverse ++ b :: a1 = (b :: l).reverse ++ a1 := by simp
        have he2 : l.reverse ++ b :: a2 = (b :: l).reverse ++ a2 := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] s1 l acc⟩
        (some ⟨some 2, none, mkS [] s1 [] (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 [] acc⟩ =
            some ⟨some 2, none, mkS [] s1 [] (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 2, none, mkS [] l [] (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some 0, none, mkS (bitEncode a) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode a) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (a, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) [] []
      have r1 := hp1 (bitEncode a).reverse (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2
      have hch := evalsToInTime_trans (evalsToInTime_trans r0 r1) r2
      rw [← hinit, ← hhalt] at hch
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (bitEncode a).length
        simp; omega) }⟩

/-- Pair swap `(a, b) ↦ (b, a)` is computable in linear time. -/
theorem isPolyTime_swap {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × β => (p.2, p.1)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s2 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l s2 acc⟩
        (some ⟨some 3, none, mkS [] [] s2 (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] [] s2 acc⟩ =
            some ⟨some 3, none, mkS [] [] s2 (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) s2 acc⟩ =
            some ⟨some 2, none, mkS [] l s2 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih s2 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] [] l acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] (b :: l) acc⟩ =
            some ⟨some 3, none, mkS [] [] l (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨a, b⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, b))) =
          ⟨some 0, none, mkS (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (a, b))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode b) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (b, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) (bitEncode b) []
      have r1 := hp1 (bitEncode b) (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (bitEncode b).reverse []
      have r3 := hp3 (bitEncode b).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a b
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (a, b)).length
        simp; omega) }⟩

/-- Conditional selector `(c, (x, y)) ↦ if c then x else y` is computable in linear time. -/
theorem isPolyTime_select {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 6, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ _ => none)
            (.pop 0 (fun _ o => o)
              (.pop 0 (fun v _ => v)
                (.branch (fun v => v == some true)
                  (.load (fun _ => none) (.goto fun _ => 1))
                  (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1))))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 2))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt))
        | 4 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ _ => none) (.goto fun _ => 4))
              (.load (fun _ => none) (.goto fun _ => 5)))
        | 5 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 5)))
              (.load (fun _ => none) (.goto fun _ => 3))) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp1 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 2, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 2, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS rest s1 []⟩
        (some ⟨some 3, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS [] s1 []⟩ = some ⟨some 3, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 2, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih s1)
  have hp3 : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 3, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp4 : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩
        (some ⟨some 5, none, mkS rest [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit [] ++ rest) [] []⟩ =
            some ⟨some 5, none, mkS rest [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit (b :: l) ++ rest) [] []⟩ =
            some ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih rest)
  have hp5 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 5, none, mkS l acc []⟩
        (some ⟨some 3, none, mkS [] (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS [] acc []⟩ = some ⟨some 3, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS (b :: l) acc []⟩ =
            some ⟨some 5, none, mkS l (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨c, x, y⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (c, (x, y)))) =
          ⟨some 0, none, mkS (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
        change initList tm (List.map id (bitEncode (c, (x, y)))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hlen : (bitEncode (c, (x, y))).length =
          3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
        change (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)).length = _
        simp [length_delimit]; omega
      cases c with
      | true =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
              ⟨none, none, mkS [] [] (bitEncode x)⟩ := by
            change haltList tm (List.map id (bitEncode x)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 1, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, h0]; rfl
          have r1 := hp1 (bitEncode x) (bitEncode y) []
          have r2 := hp2 (bitEncode y) (bitEncode x).reverse
          have r3 := hp3 (bitEncode x).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (true, (x, y))).length
            simp; omega)
      | false =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode y)) =
              ⟨none, none, mkS [] [] (bitEncode y)⟩ := by
            change haltList tm (List.map id (bitEncode y)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 4, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons, h0]; rfl
          have r4 := hp4 (bitEncode x) (bitEncode y)
          have r5 := hp5 (bitEncode y) []
          have r3 := hp3 (bitEncode y).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r5 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r4 r5) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (false, (x, y))).length
            simp; omega) }⟩

/- ### `isPolyTime_mapFst`: Apply a poly-time function to the first component of a pair -/

private inductive MFStack | inp | aRev | cRev | bRev | out deriving DecidableEq
private inductive MFLabel | parseA | readC | loadM | readM | outC | outB deriving DecidableEq

private instance : Fintype MFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aRev | 2 => .cRev | 3 => .bRev | 4 => .out
      invFun := fun | .inp => 0 | .aRev => 1 | .cRev => 2 | .bRev => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype MFLabel :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun | 0 => .parseA | 1 => .readC | 2 => .loadM | 3 => .readM | 4 => .outC | 5 => .outB
      invFun := fun | .parseA => 0 | .readC => 1 | .loadM => 2 | .readM => 3 | .outC => 4 | .outB => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkMFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : MFStack, List Bool
  | .inp => s0 | .aRev => s1 | .cRev => s2 | .bRev => s3 | .out => s4

private lemma upd_MF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .inp s0' = mkMFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_aRev (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .aRev s1' = mkMFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_cRev (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .cRev s2' = mkMFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_bRev (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .bRev s3' = mkMFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .out s4' = mkMFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- Applying a poly-time function `f` to the first component of a pair `(a, c) ↦ (f a, c)` is poly-time. -/
theorem isPolyTime_mapFst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  obtain ⟨m⟩ := hf
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := MFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := MFLabel ⊕ M.Λ
      main := .inl .parseA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : MFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .parseA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aRev) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
        | .inl .readC =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .cRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
        | .inl .loadM =>
            .pop (.inl .aRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .bRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
        | .inl .outC =>
            .pop (.inl .cRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
                (.push (.inl .out) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
        | .inl .outB =>
            .pop (.inl .bRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.push (.inl .out) (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .parseA), (none, M.initialState), mkStk (mkMFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest (l.reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .parseA), (none, M.initialState),
              mkStk (mkMFStk (delimit l ++ rest) (b :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_aRev]
          rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadC : ∀ (l aR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR (l.reverse ++ acc) [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk (b :: l) aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_cRev]; rfl
        have hr := ih aR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .loadM), (none, M.initialState),
          mkStk (mkMFStk [] l cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkMFStk [] [] cR [] []) (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] (b :: l) cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState),
              mkStk (mkMFStk [] l cR [] []) (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkMFStk [] [] cR acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .outC), (none, M.initialState),
          mkStk (mkMFStk [] [] cR (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .outC), (none, M.initialState),
              mkStk (mkMFStk [] [] cR acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkMFStk [] [] cR (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_MF_bRev]
          dsimp only [mkStk]; congr 1
          · simp [mkMFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtC : ∀ (l bR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR acc) (fun _ => [])⟩
        (some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: (l.reverse ++ acc))) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] [] bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] (b :: l) bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih bR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtB : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] (delimitAux l.reverse acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l (true :: b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev, update_mkStk_inl, upd_MF_out,
            update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + m.time + Polynomial.C 2 * outputPoly m + Polynomial.C 6
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, c⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, c))) =
          ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (bitEncode a) ++ bitEncode c) [] [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (f a, c))) =
          ⟨none, (none, M.initialState),
            mkStk (mkMFStk [] [] [] [] (delimit (bitEncode (f a)) ++ bitEncode c)) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have r1 := hparseA (bitEncode a) (bitEncode c) []
      have r2 := hreadC (bitEncode c) (bitEncode a).reverse []
      have r3 := hloadM (bitEncode a).reverse (bitEncode c).reverse []
      rw [hnilM] at r3
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r2 r3
      have r4 := evalsToInTime_embed (Γ_H := fun _ : MFStack => Bool)
        (fun _ => .readM) tm.m (fun _ => rfl) none
        (mkMFStk [] [] (bitEncode c).reverse [] []) (m.outputsFun a)
      have r5 := hreadM (bitEncode (f a)) (bitEncode c).reverse []
      have r6 := houtC (bitEncode c).reverse (bitEncode (f a)).reverse []
      have r7 := houtB (bitEncode (f a)).reverse (false :: bitEncode c)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r5 r6 r7
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6) r7
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a c
      have ha_le : (bitEncode a).length ≤ (bitEncode (a, c)).length := by omega
      have htm_le : m.time.eval (bitEncode a).length ≤ m.time.eval (bitEncode (a, c)).length :=
        poly_eval_mono m.time ha_le
      have hfa_le : (bitEncode (f a)).length ≤ (outputPoly m).eval (bitEncode (a, c)).length :=
        (output_length_le_outputPoly m a).trans (poly_eval_mono (outputPoly m) ha_le)
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode c).length + 1) + ((bitEncode a).length + 1) +
            m.time.eval (bitEncode a).length + ((bitEncode (f a)).length + 1) +
            ((bitEncode c).length + 1) + ((bitEncode (f a)).length + 1) ≤
          T.eval (bitEncode (a, c)).length := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hch hbd }⟩

/-- Pairing combinator: if `f` and `g` are poly-time, then `x ↦ (f x, g x)` is poly-time. -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) := by
  have h1 : IsPolyTime ((fun p : α × α => (f p.1, p.2)) ∘ (fun x : α => (x, x))) :=
    isPolyTime_comp isPolyTime_dup (isPolyTime_mapFst hf)
  have h2 : IsPolyTime ((fun p : β × α => (p.2, p.1)) ∘ (fun x : α => (f x, x))) :=
    isPolyTime_comp h1 isPolyTime_swap
  have h3 : IsPolyTime ((fun p : α × β => (g p.1, p.2)) ∘ (fun x : α => (x, f x))) :=
    isPolyTime_comp h2 (isPolyTime_mapFst hg)
  exact isPolyTime_comp h3 isPolyTime_swap

/-- Conditional combinator: `x ↦ if c x then f x else g x` is poly-time. -/
theorem isPolyTime_cond {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {f g : α → β}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair hf hg)) isPolyTime_select

theorem isPolyTime_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) := by
  have heq : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_const false)

theorem isPolyTime_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x || g x) := by
  have heq : (fun x => f x || g x) = (fun x => if f x then true else g x) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf (isPolyTime_const true) hg

theorem isPolyTime_beq_bool {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x == g x) := by
  have heq : (fun x => f x == g x) = (fun x => if f x then g x else !(g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_comp hg isPolyTime_not)

/- ### `isPolyTime_listFold`: Bounded-State Fold over a `List Bool` -/

/-- Bounded fold over a `List Bool` with constant context `a : α` and accumulator `st : σ`. -/
def listFold {α σ : Type} (step : α × σ × Bool → σ) (p : α × σ × List Bool) : σ :=
  p.2.2.foldl (fun s b => step (p.1, s, b)) p.2.1

lemma listFold_eq_foldl {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (bs : List Bool) :
    listFold step (a, st, bs) = bs.foldl (fun s b => step (a, s, b)) st := rfl

private inductive LFStack | inp | aDel | aBak | st | out deriving DecidableEq
private inductive LFLabel | readA | readSt | loop | pushSt | pushA | restA | readM | drainA | revOut
  deriving DecidableEq

private instance : Fintype LFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aDel | 2 => .aBak | 3 => .st | 4 => .out
      invFun := fun | .inp => 0 | .aDel => 1 | .aBak => 2 | .st => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype LFLabel :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun
        | 0 => .readA | 1 => .readSt | 2 => .loop | 3 => .pushSt | 4 => .pushA
        | 5 => .restA | 6 => .readM | 7 => .drainA | 8 => .revOut
      invFun := fun
        | .readA => 0 | .readSt => 1 | .loop => 2 | .pushSt => 3 | .pushA => 4
        | .restA => 5 | .readM => 6 | .drainA => 7 | .revOut => 8
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkLFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : LFStack, List Bool
  | .inp => s0 | .aDel => s1 | .aBak => s2 | .st => s3 | .out => s4

private lemma upd_LF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .inp s0' = mkLFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aDel (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aDel s1' = mkLFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aBak (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aBak s2' = mkLFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_st (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .st s3' = mkLFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .out s4' = mkLFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- If `step` is poly-time and all intermediate accumulator states along any prefix of `bs`
have encoded bit-length bounded by `Q(|input|)`, then `listFold step` is poly-time. -/
theorem isPolyTime_listFold {α σ : Type} [BitstringEncoding α] [BitstringEncoding σ]
    (step : α × σ × Bool → σ) (hstep : IsPolyTime step) (Q : Polynomial ℕ)
    (hQ : ∀ (a : α) (st : σ) (bs pref : List Bool), pref <+: bs →
      (bitEncode (listFold step (a, st, pref))).length ≤ Q.eval (bitEncode (a, st, bs)).length) :
    IsPolyTime (listFold step) := by
  obtain ⟨m⟩ := hstep
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := LFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := LFLabel ⊕ M.Λ
      main := .inl .readA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : LFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .readA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aDel) (fun _ => true)
                    (.push (.inl .aDel) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readA)))))
                (.push (.inl .aDel) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
        | .inl .readSt =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .st) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .loop =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.pop (.inl .inp) (fun s _ => s)
                    (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                      (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun false)
                        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA)))
        | .inl .pushSt =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA)))
        | .inl .pushA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aBak) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
        | .inl .restA =>
            .pop (.inl .aBak) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aDel) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .st) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .drainA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
        | .inl .revOut =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hreadA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readA), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readSt), (none, M.initialState),
          mkStk (mkLFStk rest ((delimit l).reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk rest (false :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_aDel]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readA), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) (b :: true :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih rest (b :: true :: acc)
        have he : (delimit l).reverse ++ b :: true :: acc = (delimit (b :: l)).reverse ++ acc := by
          simp [delimit, List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadSt : ∀ (l rest aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readSt), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) aD [] acc []) (fun _ => [])⟩
        (some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] acc []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) aD [] (b :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_st]; rfl
        have hr := ih rest aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushSt : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushSt), (none, M.initialState),
          mkStk (mkLFStk inp aD [] l []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp aD [] [] []) (initList M ((delimitAux l.reverse acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] (b :: l) []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk inp aD [] l []) (initList M ((true :: b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp aD (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushA : ∀ (l inp bak acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp l bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .restA), (none, M.initialState),
          mkStk (mkLFStk inp [] (l.reverse ++ bak) [] [])
            (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .restA), (none, M.initialState),
              mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp (b :: l) bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp l (b :: bak) [] [])
                (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aBak, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp (b :: bak) (b :: acc)
        have he1 : l.reverse ++ b :: bak = (b :: l).reverse ++ bak := by simp
        have he2 : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hrestA : ∀ (l inp aD : List Bool) (sM : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD l [] []) sM⟩
        (some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp (l.reverse ++ aD) [] [] []) sM⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ =
            some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD (b :: l) [] []) sM⟩ =
            some ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp (b :: aD) l [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih inp (b :: aD) sM
        have he : l.reverse ++ b :: aD = (b :: l).reverse ++ aD := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkLFStk inp aD [] acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk inp aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk inp aD [] acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkLFStk inp aD [] (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_LF_st]
          dsimp only [mkStk]; congr 1
          · simp [mkLFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih inp aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hdrainA : ∀ (l st : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩
        (some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] (b :: l) [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (ih st)
  have hrevOut : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] (l.reverse ++ acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inl, upd_LF_out]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloop : ∀ (a : α) (B : ℕ) (bs : List Bool) (st : σ),
      (∀ pref : List Bool, pref <+: bs → (bitEncode (listFold step (a, st, pref))).length ≤ B) →
      EvalsToInTime tm.step
        ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩
        (some ⟨some (.inl .drainA), (none, M.initialState),
          mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode (listFold step (a, st, bs))).reverse []) (fun _ => [])⟩)
        (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) := by
    intro a B bs
    induction bs with
    | nil =>
        intro st _
        have hs : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState),
              mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
    | cons b bs ih =>
        intro st hB
        let st' := step (a, st, b)
        have hstB : (bitEncode st).length ≤ B := hB [] (List.nil_prefix)
        have hst'B : (bitEncode st').length ≤ B := hB [b] ⟨bs, rfl⟩
        have hB' : ∀ pref : List Bool, pref <+: bs →
            (bitEncode (listFold step (a, st', pref))).length ≤ B := by
          intro pref hp
          rcases hp with ⟨suf, rfl⟩
          exact hB (b :: pref) ⟨suf, rfl⟩
        have hs0 : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk (bitEncode (b :: bs)) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse [])
                (initList M ([false, b].map m.inputAlphabet.invFun)).stk⟩ := by
          rw [bitEncode_listBool_cons]
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList, Function.update, mkLFStk]
          · simp [initList, Function.update, hk]
        have r1 := hpushSt (bitEncode st).reverse (bitEncode bs) (delimit (bitEncode a)).reverse [false, b]
        rw [List.reverse_reverse, delimitAux_false, List.length_reverse] at r1
        have r2 := hpushA (delimit (bitEncode a)).reverse (bitEncode bs) [] (delimit (bitEncode st) ++ [b])
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at r2
        have harg : delimit (bitEncode a) ++ (delimit (bitEncode st) ++ [b]) = bitEncode (a, st, b) := by
          simp [bitEncode, BitstringEncoding.toEncoding]
        rw [harg] at r2
        have r3 := hrestA (delimit (bitEncode a)) (bitEncode bs) []
          (initList M ((bitEncode (a, st, b)).map m.inputAlphabet.invFun)).stk
        rw [List.append_nil] at r3
        have r4 := evalsToInTime_embed (Γ_H := fun _ : LFStack => Bool)
          (fun _ => .readM) tm.m (fun _ => rfl) none
          (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] [] []) (m.outputsFun (a, st, b))
        have r5 := hreadM (bitEncode st') (bitEncode bs) (delimit (bitEncode a)).reverse []
        rw [List.append_nil] at r5
        have r6 := ih st' hB'
        have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6)
        have harglen : (bitEncode (a, st, b)).length ≤ (delimit (bitEncode a)).length + 2 * B + 2 := by
          have hdst := length_delimit (bitEncode st)
          rw [← harg, List.length_append, List.length_append, List.length_singleton]
          omega
        have htm : m.time.eval (bitEncode (a, st, b)).length ≤
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) :=
          poly_eval_mono m.time harglen
        have hbd :
            (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤
            (b :: bs).length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1 := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        exact evalsToInTime_mono hch (by
          change (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤ _
          exact hbd)
  let stepArgPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * Q + Polynomial.C 2
  let perIterPoly : Polynomial ℕ :=
    Polynomial.C 2 * Q + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 + m.time.comp stepArgPoly
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Q + Polynomial.C 5 + Polynomial.X * perIterPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, st, bs⟩ => by
      let N := (bitEncode (a, st, bs)).length
      let B := Q.eval N
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, st, bs))) =
          ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)) [] [] [] [])
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (listFold step (a, st, bs)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkLFStk [] [] [] [] (bitEncode (listFold step (a, st, bs)))) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have r1 := hreadA (bitEncode a) (delimit (bitEncode st) ++ bitEncode bs) []
      have r2 := hreadSt (bitEncode st) (bitEncode bs) (delimit (bitEncode a)).reverse []
      simp only [List.append_nil] at r1 r2
      have r3 := hloop a B bs st (fun pref hp => hQ a st bs pref hp)
      have r4 := hdrainA (delimit (bitEncode a)).reverse (bitEncode (listFold step (a, st, bs))).reverse
      have r5 := hrevOut (bitEncode (listFold step (a, st, bs))).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r4 r5
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans r1 r2) r3) r4) r5
      rw [← hinit, ← hhalt] at hch
      have hN : N = (delimit (bitEncode a)).length + (delimit (bitEncode st)).length + 3 * bs.length := by
        change (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)).length = _
        rw [List.length_append, List.length_append, length_bitEncode_listBool]; omega
      have hda_len : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := length_delimit _
      have hdst_len : (delimit (bitEncode st)).length = 2 * (bitEncode st).length + 1 := length_delimit _
      have hda_le : (delimit (bitEncode a)).length ≤ N := by omega
      have hbs_le : bs.length ≤ N := by omega
      have hfin_le : (bitEncode (listFold step (a, st, bs))).length ≤ B := hQ a st bs bs (List.prefix_refl _)
      have htm_le : m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          (m.time.comp stepArgPoly).eval N := by
        rw [Polynomial.eval_comp]
        refine poly_eval_mono m.time ?_
        simp only [stepArgPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, B]
        omega
      have hper_le : 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤ perIterPoly.eval N := by
        simp only [perIterPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          2 * B + 2 * N + 5 + (m.time.comp stepArgPoly).eval N
        omega
      have hmul_le : bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) ≤ N * perIterPoly.eval N :=
        Nat.mul_le_mul hbs_le hper_le
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode st).length + 1) +
            (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) +
            ((delimit (bitEncode a)).length + 1) +
            ((bitEncode (listFold step (a, st, bs))).length + 1) ≤ T.eval N := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change _ ≤ 2 * N + B + 5 + N * perIterPoly.eval N
        omega
      exact evalsToInTime_mono hch hbd }⟩

/- ### Leaf List & Nat Primitives -/

/-- `List.cons : Bool × List Bool → List Bool` is literally the identity on `bitEncode`! -/
theorem isPolyTime_list_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let idm := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  refine ⟨{
    tm := idm.tm
    inputAlphabet := idm.inputAlphabet
    outputAlphabet := idm.outputAlphabet
    time := idm.time
    outputsFun := fun ⟨b, l⟩ => idm.outputsFun (b, l) }⟩

/-- `List.isEmpty : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => true) (.load (fun _ => none) .halt)))
        | 1 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => none) .halt))) }
  have hdrain : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some 1, none, fun _ => l⟩
        (some ⟨none, none, fun _ => [false]⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hs : tm.step ⟨some 1, none, fun _ => []⟩ = some ⟨none, none, fun _ => [false]⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hs : tm.step ⟨some 1, none, fun _ => b :: l⟩ = some ⟨some 1, none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, none, fun _ => bitEncode l⟩ := by
        change initList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty)) =
          ⟨none, none, fun _ => [l.isEmpty]⟩ := by
        change haltList tm (List.map id (bitEncode l.isEmpty)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm.step ⟨some 0, none, fun _ => []⟩ = some ⟨none, none, fun _ => [true]⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => [])) = _
            simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm.step ⟨some 0, none, fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, none, fun _ => b :: false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain (b :: false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `headD false : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let tm2 : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Bool × Option Bool, initialState := (false, none),
      m := fun
        | 0 => .pop () (fun _ o => (false, o))
            (.branch (fun s => s.2.isSome)
              (.pop () (fun _ o => (o.getD false, none)) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => (false, none)) .halt)))
        | 1 => .pop () (fun s o => (s.1, o))
            (.branch (fun s => s.2.isSome)
              (.load (fun s => (s.1, none)) (.goto fun _ => 1))
              (.push () (fun s => s.1) (.load (fun _ => (false, none)) .halt))) }
  have hdrain : ∀ (b : Bool) (l : List Bool),
      EvalsToInTime tm2.step ⟨some 1, (b, none), fun _ => l⟩
        (some ⟨none, (false, none), fun _ => [b]⟩) (l.length + 1) := by
    intro b l; induction l with
    | nil =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => []⟩ = some ⟨none, (false, none), fun _ => [b]⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => [])) = _
          simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x l ih =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => x :: l⟩ = some ⟨some 1, (b, none), fun _ => l⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => x :: l)) = _
          simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm2.step
        (initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false)))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (false, none), fun _ => bitEncode l⟩ := by
        change initList tm2 (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false))) =
          ⟨none, (false, none), fun _ => [l.headD false]⟩ := by
        change haltList tm2 (List.map id (bitEncode (l.headD false))) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm2.step ⟨some 0, (false, none), fun _ => []⟩ =
              some ⟨none, (false, none), fun _ => [false]⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => [])) = _
            simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm2.step ⟨some 0, (false, none), fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, (b, none), fun _ => false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain b (false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `List.tail : List Bool → List Bool` is computable in constant time (1 step!). -/
theorem isPolyTime_list_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (),
      m := fun _ => .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun l =>
      { steps := 1
        evals_in_steps := by
          cases l with
          | nil => rfl
          | cons b l =>
              have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l))) =
                  ⟨some (), (), fun _ => true :: b :: false :: bitEncode l⟩ := by
                change initList tm (List.map id (bitEncode (b :: l))) = _
                rw [List.map_id, bitEncode_listBool_cons]; rfl
              have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
                  ⟨none, (), fun _ => bitEncode l⟩ := by
                change haltList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
              change tm.step (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l)))) =
                some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
              rw [hinit, hhalt]
              change some (TM2.stepAux (tm.m ()) () (fun _ => true :: b :: false :: bitEncode l)) = _
              simp only [tm, TM2.stepAux, List.tail_cons]
              congr 1
        steps_le_m := by simp } }⟩

/-- `List.append : List Bool × List Bool → List Bool` is computable in linear time. -/
theorem isPolyTime_list_append : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 l acc⟩
        (some ⟨some 3, none, mkS [] s1 [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 [] acc⟩ = some ⟨some 3, none, mkS [] s1 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 2, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 3, none, mkS [] l [] (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨l1, l2⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1, l2))) =
          ⟨some 0, none, mkS (delimit (bitEncode l1) ++ bitEncode l2) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (l1, l2))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1 ++ l2))) =
          ⟨none, none, mkS [] [] [] (bitEncode l1 ++ bitEncode l2)⟩ := by
        change haltList tm (List.map id (bitEncode (l1 ++ l2))) = _
        rw [List.map_id, bitEncode_listBool_append]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode l1) (bitEncode l2) []
      have r1 := hp1 (bitEncode l2) (bitEncode l1).reverse []
      have r2 := hp2 (bitEncode l2).reverse (bitEncode l1).reverse []
      have r3 := hp3 (bitEncode l1).reverse (bitEncode l2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair l1 l2
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (l1, l2)).length
        simp; omega) }⟩

/-- Exposing `Computability.encodeNat : ℕ → List Bool` as a `List Bool` is computable in linear time. -/
theorem isPolyTime_encodeNat : IsPolyTime (Computability.encodeNat : ℕ → List Bool) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun _ => true)
                (.push 1 (fun v => v.getD false)
                  (.push 1 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 0)))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l acc []⟩
        (some ⟨some 1, none, mkS [] ((bitEncode l).reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS [] acc []⟩ = some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS (b :: l) acc []⟩ =
            some ⟨some 0, none, mkS l (false :: b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (false :: b :: true :: acc)
        have he : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]; simp [List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] l acc⟩
        (some ⟨none, none, mkS [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun n => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode n)) =
          ⟨some 0, none, mkS (Computability.encodeNat n) [] []⟩ := by
        change initList tm (List.map id (Computability.encodeNat n)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (Computability.encodeNat n))) =
          ⟨none, none, mkS [] [] (bitEncode (Computability.encodeNat n))⟩ := by
        change haltList tm (List.map id (bitEncode (Computability.encodeNat n))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (Computability.encodeNat n) []
      have r1 := hp1 (bitEncode (Computability.encodeNat n)).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1
      have hch := evalsToInTime_trans r0 r1
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_listBool (Computability.encodeNat n)
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval (Computability.encodeNat n).length
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega) }⟩

end Combinators

/- ## Section 3: Derived Poly-Time Operations (Combinatorial via `listFold`) -/

section DerivedOps

/- ### Convenience Composition Helpers -/

lemma listFold_nil {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) :
    listFold step (a, st, []) = st := rfl

lemma listFold_cons {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (b : Bool) (bs : List Bool) :
    listFold step (a, st, b :: bs) = listFold step (a, step (a, st, b), bs) := rfl

lemma isPolyTime_comp' {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => g (f x)) :=
  isPolyTime_comp hf hg

lemma isPolyTime_fst_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp hf isPolyTime_fst

lemma isPolyTime_snd_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp hf isPolyTime_snd

lemma isPolyTime_singleton {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) :=
  isPolyTime_comp' (isPolyTime_pair hf (isPolyTime_const ([] : List Bool))) isPolyTime_list_cons

lemma isPolyTime_cons_of {α : Type} [BitstringEncoding α] {f : α → Bool} {g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x :: g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_cons

lemma isPolyTime_append_of {α : Type} [BitstringEncoding α] {f g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_append

lemma isPolyTime_snoc_of {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ [g x]) :=
  isPolyTime_append_of hf (isPolyTime_singleton hg)

lemma isPolyTime_not_of {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) :=
  isPolyTime_comp' hf isPolyTime_not

lemma isPolyTime_headD_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).headD false) :=
  isPolyTime_comp' hf isPolyTime_list_headD

lemma isPolyTime_tail_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) :=
  isPolyTime_comp' hf isPolyTime_list_tail

lemma isPolyTime_isEmpty_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  isPolyTime_comp' hf isPolyTime_list_isEmpty

lemma length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

lemma prefix_length_le {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) : l₁.length ≤ l₂.length := by
  rcases h with ⟨t, rfl⟩; simp

/- ### 1. `delimit` and `popBlock` (Self-Delimiting Packing & Unpacking) -/

private def delimitStep (p : Bool × List Bool × Bool) : List Bool :=
  p.2.1 ++ [true, p.2.2]

private lemma listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    listFold delimitStep (a, acc, bs) ++ [false] = acc ++ delimit bs := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil, delimit]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp [delimit, List.append_assoc]

private lemma length_listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    (listFold delimitStep (a, acc, bs)).length = acc.length + 2 * bs.length := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp; omega

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have hstep : IsPolyTime delimitStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_singleton (isPolyTime_snd_of isPolyTime_snd)))
  have hfold : IsPolyTime (listFold delimitStep) := by
    refine isPolyTime_listFold delimitStep hstep (Polynomial.C 2 * Polynomial.X) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_delimitStep,
      length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_bool,
      length_bitEncode_listBool, length_bitEncode_listBool]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have heq : delimit = fun l => listFold delimitStep (false, [], l) ++ [false] := by
    funext l; rw [listFold_delimitStep]; rfl
  rw [heq]
  exact isPolyTime_append_of
    (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold)
    (isPolyTime_const [false])

private abbrev PopState := (Bool × Bool) × (List Bool × List Bool)

private def popStep (p : Bool × PopState × Bool) : PopState :=
  let done := p.2.1.1.1
  let readBit := p.2.1.1.2
  let blk := p.2.1.2.1
  let rest := p.2.1.2.2
  let b := p.2.2
  if done then ((true, false), (blk, rest ++ [b]))
  else if readBit then ((false, false), (blk ++ [b], rest))
  else if b then ((false, true), (blk, rest))
  else ((true, false), (blk, rest))

/-- Parse one self-delimiting block from a raw `List Bool`, returning `(ok, blk, rest)`. -/
def popBlock (l : List Bool) : Bool × List Bool × List Bool :=
  let st := listFold popStep (false, ((false, false), ([], [])), l)
  (st.1.1, st.2.1, st.2.2)

private lemma length_popStep_sum (a : Bool) (st : PopState) (bs : List Bool) :
    (listFold popStep (a, st, bs)).2.1.length + (listFold popStep (a, st, bs)).2.2.length ≤
      st.2.1.length + st.2.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]
      have h1 := ih (popStep (a, st, b))
      have h2 : (popStep (a, st, b)).2.1.length + (popStep (a, st, b)).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        unfold popStep
        rcases st with ⟨⟨d, r⟩, ⟨blk, rest⟩⟩
        cases d <;> cases r <;> cases b <;> simp <;> omega
      simp only [List.length_cons]; omega

lemma length_popBlock_le (l : List Bool) :
    (popBlock l).2.1.length + (popBlock l).2.2.length ≤ l.length := by
  have h := length_popStep_sum false ((false, false), ([], [])) l
  simpa [popBlock] using h

lemma listFold_append (step : α × β × Bool → β) (a : α) (s : β) (l₁ l₂ : List Bool) :
    listFold step (a, s, l₁ ++ l₂) = listFold step (a, listFold step (a, s, l₁), l₂) :=
  List.foldl_append

private lemma listFold_popStep_delimit (a : Bool) (blk acc : List Bool) :
    listFold popStep (a, ((false, false), (acc, [])), delimit blk) =
      ((true, false), (acc ++ blk, [])) := by
  induction blk generalizing acc with
  | nil => simp [delimit, listFold_cons, listFold_nil, popStep]
  | cons b blk ih =>
      simp only [delimit]
      rw [listFold_cons, listFold_cons]
      dsimp only [popStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [b])]; simp [List.append_assoc]

private lemma listFold_popStep_done (a : Bool) (blk rest accR : List Bool) :
    listFold popStep (a, ((true, false), (blk, accR)), rest) =
      ((true, false), (blk, accR ++ rest)) := by
  induction rest generalizing accR with
  | nil => simp [listFold_nil]
  | cons b rest ih =>
      rw [listFold_cons]; dsimp only [popStep]
      simp only [↓reduceIte]
      rw [ih (accR ++ [b])]; simp [List.append_assoc]

lemma popBlock_delimit_append (blk rest : List Bool) :
    popBlock (delimit blk ++ rest) = (true, blk, rest) := by
  dsimp only [popBlock]
  rw [listFold_append, listFold_popStep_delimit, List.nil_append, listFold_popStep_done, List.nil_append]

theorem isPolyTime_popBlock : IsPolyTime popBlock := by
  have hSt : IsPolyTime (fun p : Bool × PopState × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hDone := isPolyTime_fst_of (isPolyTime_fst_of hSt)
  have hRead := isPolyTime_snd_of (isPolyTime_fst_of hSt)
  have hBlk := isPolyTime_fst_of (isPolyTime_snd_of hSt)
  have hRest := isPolyTime_snd_of (isPolyTime_snd_of hSt)
  have hB : IsPolyTime (fun p : Bool × PopState × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime popStep := by
    unfold popStep
    exact isPolyTime_cond hDone
      (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk (isPolyTime_snoc_of hRest hB)))
      (isPolyTime_cond hRead
        (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_snoc_of hBlk hB) hRest))
        (isPolyTime_cond hB
          (isPolyTime_pair (isPolyTime_const (false, true)) (isPolyTime_pair hBlk hRest))
          (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk hRest))))
  have hfold : IsPolyTime (listFold popStep) := by
    refine isPolyTime_listFold popStep hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 15) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    have hsum := length_popStep_sum a st pref
    have hstlen : (bitEncode (listFold popStep (a, st, pref))).length =
        10 + 6 * (listFold popStep (a, st, pref)).2.1.length +
          3 * (listFold popStep (a, st, pref)).2.2.length := by
      rcases listFold popStep (a, st, pref) with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    have hinplen : (bitEncode (a, st, bs)).length =
        14 + 2 * (6 * st.2.1.length + 3 * st.2.2.length + 10) + 3 * bs.length - 10 := by
      rcases st with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold popBlock
  have hrun : IsPolyTime (fun l : List Bool => listFold popStep (false, ((false, false), ([], [])), l)) :=
    isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ((false, false), (([] : List Bool), ([] : List Bool)))) isPolyTime_id)) hfold
  exact isPolyTime_pair (isPolyTime_fst_of (isPolyTime_fst_of hrun)) (isPolyTime_snd_of hrun)

/- ### Packing & Unpacking 4-, 5-, and 6-Tuples of `List Bool` -/

def pack4 (p : (List Bool × List Bool) × (List Bool × List Bool)) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ p.2.2

def unpack4 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  (r1.1 && r2.1 && r3.1, ((r1.2.1, r2.2.1), (r3.2.1, r3.2.2)))

def pack5 (p : (List Bool × List Bool) × (List Bool × (List Bool × List Bool))) : List Bool :=
  delimit p.1.1 ++ delimit p.1.2 ++ delimit p.2.1 ++ delimit p.2.2.1 ++ p.2.2.2

def unpack5 (x : List Bool) : Bool × (List Bool × List Bool) × (List Bool × (List Bool × List Bool)) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  (r1.1 && r2.1 && r3.1 && r4.1, ((r1.2.1, r2.2.1), (r3.2.1, (r4.2.1, r4.2.2))))

def pack6 (p : ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool)) : List Bool :=
  delimit p.1.1.1 ++ delimit p.1.1.2 ++ delimit p.1.2.1 ++ delimit p.1.2.2 ++ delimit [p.2.1] ++ p.2.2

def unpack6 (x : List Bool) : Bool × ((List Bool × List Bool) × (List Bool × List Bool)) × (Bool × List Bool) :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  let r5 := popBlock r4.2.2
  (r1.1 && r2.1 && r3.1 && r4.1 && r5.1, (((r1.2.1, r2.2.1), (r3.2.1, r4.2.1)), (r5.2.1.headD false, r5.2.2)))

lemma unpack4_pack4 (a b c d : List Bool) :
    unpack4 (pack4 ((a, b), (c, d))) = (true, ((a, b), (c, d))) := by
  simp [unpack4, pack4, List.append_assoc, popBlock_delimit_append]

lemma unpack5_pack5 (a b c d e : List Bool) :
    unpack5 (pack5 ((a, b), (c, (d, e)))) = (true, ((a, b), (c, (d, e)))) := by
  simp [unpack5, pack5, List.append_assoc, popBlock_delimit_append]

lemma unpack6_pack6 (a b c d : List Bool) (bit : Bool) (pref : List Bool) :
    unpack6 (pack6 (((a, b), (c, d)), (bit, pref))) = (true, (((a, b), (c, d)), (bit, pref))) := by
  simp [unpack6, pack6, List.append_assoc, popBlock_delimit_append]

lemma unpack5_uN_le (x : List Bool) : (unpack5 x).2.1.1.length ≤ x.length := by
  have h := length_popBlock_le x; dsimp [unpack5]; omega

lemma unpack6_uN_uS_le (x : List Bool) :
    (unpack6 x).2.1.1.1.length + (unpack6 x).2.1.1.2.length ≤ x.length := by
  have h1 := length_popBlock_le x
  have h2 := length_popBlock_le (popBlock x).2.2
  dsimp [unpack6]; omega

theorem isPolyTime_pack4 : IsPolyTime pack4 := by
  unfold pack4
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
        (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack4 : IsPolyTime unpack4 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  unfold unpack4
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2)) (isPolyTime_fst_of h3))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_snd_of (isPolyTime_snd_of h3))))

theorem isPolyTime_pack5 : IsPolyTime pack5 := by
  unfold pack5
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_fst) isPolyTime_delimit)
          (isPolyTime_comp' (isPolyTime_snd_of isPolyTime_fst) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_fst_of isPolyTime_snd) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_snd))

theorem isPolyTime_unpack5 : IsPolyTime unpack5 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  unfold unpack5
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h4)) (isPolyTime_snd_of (isPolyTime_snd_of h4)))))

theorem isPolyTime_pack6 : IsPolyTime pack6 := by
  unfold pack6
  exact isPolyTime_append_of
    (isPolyTime_append_of
      (isPolyTime_append_of
        (isPolyTime_append_of
          (isPolyTime_append_of
            (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit)
            (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_fst_of isPolyTime_fst)) isPolyTime_delimit))
          (isPolyTime_comp' (isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
        (isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_fst)) isPolyTime_delimit))
      (isPolyTime_comp' (isPolyTime_singleton (isPolyTime_fst_of isPolyTime_snd)) isPolyTime_delimit))
    (isPolyTime_snd_of isPolyTime_snd)

theorem isPolyTime_unpack6 : IsPolyTime unpack6 := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  have h5 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h4)) isPolyTime_popBlock
  unfold unpack6
  exact isPolyTime_pair
    (isPolyTime_and (isPolyTime_and (isPolyTime_and (isPolyTime_and
      (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
      (isPolyTime_fst_of h3)) (isPolyTime_fst_of h4)) (isPolyTime_fst_of h5))
    (isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_fst_of (isPolyTime_snd_of h4))))
      (isPolyTime_pair
        (isPolyTime_headD_of (isPolyTime_fst_of (isPolyTime_snd_of h5)))
        (isPolyTime_snd_of (isPolyTime_snd_of h5))))

/- ### 2. List Comparison, Prefix, Splitting, Indexing, Replication, Unary Polynomials -/

private def lenEqStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty, p.2.1.2.tail)

def listLenEq (p : List Bool × List Bool) : Bool :=
  let st := listFold lenEqStep (false, (true, p.2), p.1)
  st.1 && st.2.isEmpty

private lemma listFold_lenEqStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold lenEqStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_lenEqStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    ((listFold lenEqStep (a, (ok, rem), bs)).1 && (listFold lenEqStep (a, (ok, rem), bs)).2.isEmpty) =
      (ok && decide (bs.length = rem.length)) := by
  induction bs generalizing ok rem with
  | nil =>
      cases rem <;> cases ok <;> simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [lenEqStep]
      cases rem with
      | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, List.tail_nil]
          rw [ih]; simp
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.tail_cons]
          rw [ih]
          cases ok <;> simp

lemma listLenEq_iff (l₁ l₂ : List Bool) : listLenEq (l₁, l₂) = true ↔ l₁.length = l₂.length := by
  unfold listLenEq; rw [listFold_lenEqStep_spec]; simp

theorem isPolyTime_listLenEq : IsPolyTime listLenEq := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hstep : IsPolyTime lenEqStep := by
    unfold lenEqStep
    exact isPolyTime_pair
      (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of (isPolyTime_snd_of hSt))))
      (isPolyTime_tail_of (isPolyTime_snd_of hSt))
  have hfold : IsPolyTime (listFold lenEqStep) := by
    refine isPolyTime_listFold lenEqStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_lenEqStep_len a ok rem pref
    rcases hst : listFold lenEqStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold listLenEq
  have hrun := isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold
  exact isPolyTime_and (isPolyTime_fst_of hrun) (isPolyTime_isEmpty_of (isPolyTime_snd_of hrun))

private def isPrefStep (p : Bool × (Bool × List Bool) × Bool) : Bool × List Bool :=
  (p.2.1.1 && !p.2.1.2.isEmpty && (p.2.1.2.headD false == p.2.2), p.2.1.2.tail)

def listIsPrefix (p : List Bool × List Bool) : Bool :=
  (listFold isPrefStep (false, (true, p.2), p.1)).1

private lemma listFold_isPrefStep_len (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).2.length ≤ rem.length := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      exact (ih _ rem.tail).trans (by simp)

private lemma listFold_isPrefStep_spec (a : Bool) (ok : Bool) (rem bs : List Bool) :
    (listFold isPrefStep (a, (ok, rem), bs)).1 = true ↔ (ok = true ∧ bs <+: rem) := by
  induction bs generalizing ok rem with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [isPrefStep]
      rw [ih]
      cases rem with
      | nil => simp
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true, List.headD_cons,
            List.tail_cons, Bool.and_eq_true, beq_iff_eq, List.cons_prefix_cons]
          tauto

lemma listIsPrefix_iff (pref w : List Bool) : listIsPrefix (pref, w) = true ↔ pref <+: w := by
  unfold listIsPrefix; rw [listFold_isPrefStep_spec]; simp

theorem isPolyTime_listIsPrefix : IsPolyTime listIsPrefix := by
  have hSt : IsPolyTime (fun p : Bool × (Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime isPrefStep := by
    unfold isPrefStep
    exact isPolyTime_pair
      (isPolyTime_and
        (isPolyTime_and (isPolyTime_fst_of hSt) (isPolyTime_not_of (isPolyTime_isEmpty_of hRem)))
        (isPolyTime_beq_bool (isPolyTime_headD_of hRem) (isPolyTime_snd_of isPolyTime_snd)))
      (isPolyTime_tail_of hRem)
  have hfold : IsPolyTime (listFold isPrefStep) := by
    refine isPolyTime_listFold isPrefStep hstep (Polynomial.X + Polynomial.C 4) ?_
    intro a ⟨ok, rem⟩ bs pref _
    have hle := listFold_isPrefStep_len a ok rem pref
    rcases hst : listFold isPrefStep (a, (ok, rem), pref) with ⟨ok', rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold listIsPrefix
  exact isPolyTime_fst_of (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) isPolyTime_snd) isPolyTime_fst)) hfold)

private def takeDropStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.2.isEmpty then p.2.1
  else (p.2.1.1 ++ [p.2.1.2.headD false], p.2.1.2.tail)

def takeDrop (p : List Bool × List Bool) : List Bool × List Bool :=
  listFold takeDropStep (false, ([], p.2), p.1)

private lemma listFold_takeDropStep_spec (a : Bool) (acc rem u : List Bool) :
    listFold takeDropStep (a, (acc, rem), u) = (acc ++ rem.take u.length, rem.drop u.length) := by
  induction u generalizing acc rem with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [takeDropStep]
      cases rem with
      | nil => simp [ih]
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          rw [ih (acc ++ [r]) rem]
          simp [List.append_assoc]

lemma takeDrop_eq (u l : List Bool) : takeDrop (u, l) = (l.take u.length, l.drop u.length) := by
  unfold takeDrop; rw [listFold_takeDropStep_spec]; simp

theorem isPolyTime_takeDrop : IsPolyTime takeDrop := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hTaken := isPolyTime_fst_of hSt
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime takeDropStep := by
    unfold takeDropStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_snoc_of hTaken (isPolyTime_headD_of hRem)) (isPolyTime_tail_of hRem))
  have hfold : IsPolyTime (listFold takeDropStep) := by
    refine isPolyTime_listFold takeDropStep hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ?_
    intro a ⟨acc, rem⟩ bs pref _
    rw [listFold_takeDropStep_spec]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_append, List.length_take, List.length_drop,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_snd) isPolyTime_fst)) hfold

private def getDCountStep (p : Bool × List Bool × Bool) : List Bool :=
  if p.2.2 then p.2.1.tail else p.2.1

def getDCount (p : List Bool × List Bool) : Bool :=
  (listFold getDCountStep (false, p.1, p.2)).headD false

private lemma listFold_getDCountStep_eq (a : Bool) (w u : List Bool) :
    listFold getDCountStep (a, w, u) = w.drop (u.count true) := by
  induction u generalizing w with
  | nil => simp [listFold_nil]
  | cons b u ih =>
      rw [listFold_cons]; dsimp only [getDCountStep]
      rw [ih]
      cases b with
      | false => simp
      | true => simp [List.drop_tail]

lemma drop_headD_eq_getD (w : List Bool) (k : ℕ) : (w.drop k).headD false = w.getD k false := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih =>
      cases k with
      | zero => simp
      | succ k => simp

lemma getDCount_eq (w u : List Bool) : getDCount (w, u) = w.getD (u.count true) false := by
  unfold getDCount; rw [listFold_getDCountStep_eq, drop_headD_eq_getD]

theorem isPolyTime_getDCount : IsPolyTime getDCount := by
  have hW : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hB : IsPolyTime (fun p : Bool × List Bool × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime getDCountStep := by
    unfold getDCountStep; exact isPolyTime_cond hB (isPolyTime_tail_of hW) hW
  have hfold : IsPolyTime (listFold getDCountStep) := by
    refine isPolyTime_listFold getDCountStep hstep Polynomial.X ?_
    intro a w bs pref _
    rw [listFold_getDCountStep_eq]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_drop, Polynomial.eval_X]
    omega
  unfold getDCount
  exact isPolyTime_headD_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hfold)

private def repStep (c : Bool) (p : Bool × List Bool × Bool) : List Bool := c :: p.2.1

def mapConstList (c : Bool) (l : List Bool) : List Bool :=
  listFold (repStep c) (false, [], l)

private lemma listFold_repStep (c a : Bool) (acc l : List Bool) :
    listFold (repStep c) (a, acc, l) = List.replicate l.length c ++ acc := by
  induction l generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ l ih =>
      rw [listFold_cons]; dsimp only [repStep]
      rw [ih (c :: acc), List.length_cons, List.replicate_succ']
      simp [List.append_assoc]

lemma mapConstList_eq (c : Bool) (l : List Bool) : mapConstList c l = List.replicate l.length c := by
  unfold mapConstList; rw [listFold_repStep]; simp

theorem isPolyTime_mapConstList (c : Bool) : IsPolyTime (mapConstList c) := by
  have hstep : IsPolyTime (repStep c) :=
    isPolyTime_cons_of (isPolyTime_const c) (isPolyTime_fst_of isPolyTime_snd)
  have hfold : IsPolyTime (listFold (repStep c)) := by
    refine isPolyTime_listFold (repStep c) hstep Polynomial.X ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [listFold_repStep]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_append, List.length_replicate, Polynomial.eval_X]
    omega
  unfold mapConstList
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold

private def unaryMulStep (p : List Bool × List Bool × Bool) : List Bool := p.2.1 ++ p.1

def unaryMul (p : List Bool × List Bool) : List Bool :=
  listFold unaryMulStep (p.2, [], p.1)

private lemma length_listFold_unaryMulStep (v acc u : List Bool) :
    (listFold unaryMulStep (v, acc, u)).length = acc.length + u.length * v.length := by
  induction u generalizing acc with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [unaryMulStep]
      rw [ih (acc ++ v)]
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

lemma length_unaryMul (u v : List Bool) : (unaryMul (u, v)).length = u.length * v.length := by
  unfold unaryMul; rw [length_listFold_unaryMulStep]; simp

lemma unaryMul_eq_replicate (u v : List Bool) (hv : v = List.replicate v.length true) :
    unaryMul (u, v) = List.replicate (u.length * v.length) true := by
  have haux : ∀ acc k, acc = List.replicate k true →
      listFold unaryMulStep (v, acc, u) = List.replicate (k + u.length * v.length) true := by
    induction u with
    | nil => intro acc k h; simp [listFold_nil, h]
    | cons _ u ih =>
        intro acc k h
        rw [listFold_cons]; dsimp only [unaryMulStep]
        rw [ih (acc ++ v) (k + v.length) (by rw [h, List.replicate_add]; conv_lhs => rw [hv])]
        congr 1; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  simpa [unaryMul] using haux [] 0 rfl

theorem isPolyTime_unaryMul : IsPolyTime unaryMul := by
  have hstep : IsPolyTime unaryMulStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd) isPolyTime_fst
  have hfold : IsPolyTime (listFold unaryMulStep) := by
    refine isPolyTime_listFold unaryMulStep hstep (Polynomial.X + Polynomial.X * Polynomial.X) ?_
    intro v st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_unaryMulStep]
    have hN : (bitEncode (v, st, bs)).length ≥ 3 * v.length + 3 * st.length + 3 * bs.length := by
      simp only [length_bitEncode_pair, length_bitEncode_listBool]; omega
    have hmul : pref.length * v.length ≤ bs.length * v.length := Nat.mul_le_mul_right _ hplen
    have hsq : 3 * (bs.length * v.length) ≤ (bitEncode (v, st, bs)).length * (bitEncode (v, st, bs)).length := by
      have h1 : bs.length ≤ (bitEncode (v, st, bs)).length := by omega
      have h2 : 3 * v.length ≤ (bitEncode (v, st, bs)).length := by omega
      calc 3 * (bs.length * v.length) = bs.length * (3 * v.length) := by ring
        _ ≤ _ := Nat.mul_le_mul h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega
  unfold unaryMul
  exact isPolyTime_comp' (isPolyTime_pair isPolyTime_snd
    (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_fst)) hfold

end DerivedOps


/- ## Section 4: Big-Endian Bit Representation & Lexicographic Order -/

section BigEndian

/-- Big-endian natural value of a bitstring, matching `R3.H2` definitionally. -/
def valBE (x : List Bool) : ℕ :=
  x.foldl (fun a b => 2 * a + cond b 1 0) 0

private lemma foldl_valBE_shift (acc : ℕ) (l : List Bool) :
    l.foldl (fun a b => 2 * a + cond b 1 0) acc = acc * 2 ^ l.length + valBE l := by
  induction l generalizing acc with
  | nil => simp [valBE]
  | cons b l ih =>
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      rw [ih (2 * acc + cond b 1 0)]
      have h0 : valBE (b :: l) = (cond b 1 0) * 2 ^ l.length + valBE l := by
        simpa [valBE] using ih (cond b 1 0)
      rw [h0]
      ring

lemma valBE_nil : valBE [] = 0 := rfl

lemma valBE_cons (b : Bool) (l : List Bool) :
    valBE (b :: l) = (cond b 1 0) * 2 ^ l.length + valBE l := by
  simpa [valBE] using foldl_valBE_shift (cond b 1 0) l

lemma valBE_snoc (l : List Bool) (b : Bool) :
    valBE (l ++ [b]) = 2 * valBE l + cond b 1 0 := by
  simp [valBE, List.foldl_append]

lemma valBE_lt_two_pow (l : List Bool) : valBE l < 2 ^ l.length := by
  induction l with
  | nil => simp [valBE]
  | cons b l ih =>
      rw [valBE_cons, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

lemma valBE_inj {x y : List Bool} (hlen : x.length = y.length) (hval : valBE x = valBE y) :
    x = y := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a x ih =>
      cases y with
      | nil => simp at hlen
      | cons b y =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [valBE_cons, valBE_cons, hlen] at hval
          have hx := valBE_lt_two_pow x
          have hy := valBE_lt_two_pow y
          rw [hlen] at hx
          cases a <;> cases b
          · simp at hval; exact congrArg (false :: ·) (ih hlen hval)
          · simp at hval; omega
          · simp at hval; omega
          · simp at hval; exact congrArg (true :: ·) (ih hlen hval)

/-- Fixed-width `n`-bit big-endian binary representation of `j mod 2^n`. -/
def natToBitsBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => natToBitsBE n (j / 2) ++ [decide (j % 2 = 1)]

lemma length_natToBitsBE (n j : ℕ) : (natToBitsBE n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [natToBitsBE, ih]

lemma valBE_natToBitsBE_mod (n j : ℕ) : valBE (natToBitsBE n j) = j % 2 ^ n := by
  induction n generalizing j with
  | zero => simp [natToBitsBE, valBE, Nat.mod_one]
  | succ n ih =>
      rw [natToBitsBE, valBE_snoc, ih (j / 2)]
      have hdiv : j % 2 ^ (n + 1) = 2 * ((j / 2) % 2 ^ n) + j % 2 := by
        rw [pow_succ', ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod j 2 (2 ^ n)]
        omega
      rw [hdiv]
      have hmod2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]

lemma valBE_natToBitsBE {n j : ℕ} (hj : j < 2 ^ n) : valBE (natToBitsBE n j) = j := by
  rw [valBE_natToBitsBE_mod, Nat.mod_eq_of_lt hj]

lemma natToBitsBE_valBE (x : List Bool) : natToBitsBE x.length (valBE x) = x := by
  apply valBE_inj (length_natToBitsBE x.length (valBE x))
  exact valBE_natToBitsBE (valBE_lt_two_pow x)

private def ltBitsBEStep (p : Bool × ((Bool × Bool) × List Bool) × Bool) :
    (Bool × Bool) × List Bool :=
  let dec := p.2.1.1.1
  let res := p.2.1.1.2
  let rem := p.2.1.2
  let a := p.2.2
  let b := rem.headD false
  let newDec := dec || !(a == b)
  let newRes := (dec && res) || (!dec && !a && b)
  ((newDec, newRes), rem.tail)

/-- Poly-time big-endian lexicographic strict comparison on equal-length bitstrings. -/
def ltBitsBE (p : List Bool × List Bool) : Bool :=
  (listFold ltBitsBEStep (false, ((false, false), p.2), p.1)).1.2

private lemma listFold_ltBitsBEStep_len (u : Bool) (dec res : Bool) (rem xs : List Bool) :
    (listFold ltBitsBEStep (u, ((dec, res), rem), xs)).2.length ≤ rem.length := by
  induction xs generalizing dec res rem with
  | nil => simp [listFold_nil]
  | cons a xs ih =>
      rw [listFold_cons]; dsimp only [ltBitsBEStep]
      exact (ih _ _ rem.tail).trans (by simp)

private lemma listFold_ltBitsBEStep_dec_true (u res : Bool) (rem xs : List Bool) :
    (listFold ltBitsBEStep (u, ((true, res), rem), xs)).1.2 = res := by
  induction xs generalizing rem with
  | nil => simp [listFold_nil]
  | cons a xs ih =>
      rw [listFold_cons]; dsimp only [ltBitsBEStep]
      simpa using ih rem.tail

private lemma listFold_ltBitsBEStep_spec (u : Bool) (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    (listFold ltBitsBEStep (u, ((false, false), ys), xs)).1.2 = true ↔ valBE xs < valBE ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [listFold_nil, valBE]
      | cons _ _ => simp at hlen
  | cons a xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons b ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [listFold_cons]; dsimp only [ltBitsBEStep]
          simp only [List.headD_cons, List.tail_cons, Bool.false_or, Bool.false_and,
            Bool.not_false, Bool.true_and]
          rw [valBE_cons, valBE_cons, hlen]
          have hx := valBE_lt_two_pow xs
          have hy := valBE_lt_two_pow ys
          rw [hlen] at hx
          cases a <;> cases b
          · simp only [beq_self_eq_true, Bool.not_true, Bool.and_false]
            rw [ih ys hlen]; simp
          · have hft : (!((false : Bool) == true)) = true := rfl
            simp only [hft, Bool.not_false, Bool.and_true]
            rw [listFold_ltBitsBEStep_dec_true]
            simp; omega
          · have htf : (!((true : Bool) == false)) = true := rfl
            simp only [htf, Bool.not_true, Bool.false_and]
            rw [listFold_ltBitsBEStep_dec_true]
            simp; omega
          · simp only [beq_self_eq_true, Bool.not_true, Bool.false_and]
            rw [ih ys hlen]; simp

lemma ltBitsBE_iff {x y : List Bool} (hlen : x.length = y.length) :
    ltBitsBE (x, y) = true ↔ valBE x < valBE y :=
  listFold_ltBitsBEStep_spec false x y hlen

theorem isPolyTime_ltBitsBE : IsPolyTime ltBitsBE := by
  have hSt : IsPolyTime (fun p : Bool × ((Bool × Bool) × List Bool) × Bool => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hDec := isPolyTime_fst_of (isPolyTime_fst_of hSt)
  have hRes := isPolyTime_snd_of (isPolyTime_fst_of hSt)
  have hRem := isPolyTime_snd_of hSt
  have hA : IsPolyTime (fun p : Bool × ((Bool × Bool) × List Bool) × Bool => p.2.2) :=
    isPolyTime_snd_of isPolyTime_snd
  have hB := isPolyTime_headD_of hRem
  have hNewDec := isPolyTime_or hDec (isPolyTime_not_of (isPolyTime_beq_bool hA hB))
  have hNewRes := isPolyTime_or (isPolyTime_and hDec hRes)
    (isPolyTime_and (isPolyTime_and (isPolyTime_not_of hDec) (isPolyTime_not_of hA)) hB)
  have hstep : IsPolyTime ltBitsBEStep := by
    unfold ltBitsBEStep
    exact isPolyTime_pair (isPolyTime_pair hNewDec hNewRes) (isPolyTime_tail_of hRem)
  have hfold : IsPolyTime (listFold ltBitsBEStep) := by
    refine isPolyTime_listFold ltBitsBEStep hstep (Polynomial.X + Polynomial.C 12) ?_
    intro u st bs pf _
    rcases st with ⟨⟨dec, res⟩, rem⟩
    have hle := listFold_ltBitsBEStep_len u dec res rem pf
    rcases hst : listFold ltBitsBEStep (u, ((dec, res), rem), pf) with ⟨⟨d', r'⟩, rem'⟩
    rw [hst] at hle
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hle ⊢
    omega
  unfold ltBitsBE
  exact isPolyTime_snd_of (isPolyTime_fst_of (isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const (false, false)) isPolyTime_snd)
        isPolyTime_fst)) hfold))

end BigEndian

/- ## Section 5: `B₂` Circuit Representation, Fixed-Length Encoding, & Poly-Time Evaluator -/

section B2Circuits

abbrev B2Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev B2Circuit := List B2Gate × ℕ

/-- Circuit validity predicate, definitionally equal to `valid` in `R3.H2`. -/
def b2Valid (n : ℕ) (c : B2Circuit) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

/-- Wire evaluation list of a `B₂` gate sequence on input `x`. -/
def b2Wires (gs : List B2Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

/-- Circuit evaluation, definitionally equal to `run` in `R3.H2`. -/
def b2Run (c : B2Circuit) (x : List Bool) : Bool :=
  (b2Wires c.1 x)[c.2]?.getD false

/-- `table` has a valid `B₂` circuit of size `≤ bound`, definitionally equal to `small` in `R3.H2`. -/
def b2Small (n bound : ℕ) (table : List Bool) : Prop :=
  ∃ c : B2Circuit, b2Valid n c ∧ c.1.length ≤ bound ∧
    ∀ x : List Bool, x.length = n →
      b2Run c x = (table[valBE x]?).getD false

/-- Fixed bit-length of a unary-wire-indexed `B₂` circuit of size `S` on `n` inputs. -/
def b2CircLen (n S : ℕ) : ℕ := S * (4 + 2 * (n + S)) + (n + S - 1)

/-- 4-bit lookup table evaluation for any binary Boolean gate. -/
def evalLUT (t00 t01 t10 t11 a b : Bool) : Bool :=
  (!a && !b && t00) || (!a && b && t01) || (a && !b && t10) || (a && b && t11)

lemma evalLUT_eq (op : Bool → Bool → Bool) (a b : Bool) :
    evalLUT (op false false) (op false true) (op true false) (op true true) a b = op a b := by
  cases a <;> cases b <;> simp [evalLUT]

def gateStepB2 (p : List Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  let uW := p.1
  let w := p.2.1.1
  let c0 := p.2.1.2
  let t00 := c0.headD false
  let c1 := c0.tail
  let t01 := c1.headD false
  let c2 := c1.tail
  let t10 := c2.headD false
  let c3 := c2.tail
  let t11 := c3.headD false
  let c4 := c3.tail
  let td1 := takeDrop (uW, c4)
  let td2 := takeDrop (uW, td1.2)
  let vA := getDCount (w, td1.1)
  let vB := getDCount (w, td2.1)
  (w ++ [evalLUT t00 t01 t10 t11 vA vB], td2.2)

/-- Fixed-length poly-time `B₂` circuit evaluator taking `((uN, uS), (c, x))`. -/
def evalB2Circ (p : (List Bool × List Bool) × (List Bool × List Bool)) : Bool :=
  let uN := p.1.1
  let uS := p.1.2
  let c := p.2.1
  let x := p.2.2
  let uW := uN ++ uS
  let res := listFold gateStepB2 (uW, (x, c), uS)
  let tdO := takeDrop (uW.tail, res.2)
  getDCount (res.1, tdO.1)

private lemma length_listFold_gateStepB2 (uW w c uS : List Bool) :
    (listFold gateStepB2 (uW, (w, c), uS)).1.length = w.length + uS.length ∧
    (listFold gateStepB2 (uW, (w, c), uS)).2.length ≤ c.length := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStepB2]
      rw [takeDrop_eq, takeDrop_eq]
      rcases ih _ (((c.tail.tail.tail.tail).drop uW.length).drop uW.length) with ⟨h1, h2⟩
      refine ⟨by rw [h1]; simp; omega, h2.trans ?_⟩
      simp

theorem isPolyTime_evalB2Circ : IsPolyTime evalB2Circ := by
  have hUW : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.1) := isPolyTime_fst
  have hSt : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hW := isPolyTime_fst_of hSt
  have hC0 := isPolyTime_snd_of hSt
  have hT00 := isPolyTime_headD_of hC0
  have hC1 := isPolyTime_tail_of hC0
  have hT01 := isPolyTime_headD_of hC1
  have hC2 := isPolyTime_tail_of hC1
  have hT10 := isPolyTime_headD_of hC2
  have hC3 := isPolyTime_tail_of hC2
  have hT11 := isPolyTime_headD_of hC3
  have hC4 := isPolyTime_tail_of hC3
  have hTD1 := isPolyTime_comp' (isPolyTime_pair hUW hC4) isPolyTime_takeDrop
  have hTD2 := isPolyTime_comp' (isPolyTime_pair hUW (isPolyTime_snd_of hTD1)) isPolyTime_takeDrop
  have hVA := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD1)) isPolyTime_getDCount
  have hVB := isPolyTime_comp' (isPolyTime_pair hW (isPolyTime_fst_of hTD2)) isPolyTime_getDCount
  have hOut : IsPolyTime (fun p : List Bool × (List Bool × List Bool) × Bool =>
      evalLUT (p.2.1.2.headD false) (p.2.1.2.tail.headD false)
        (p.2.1.2.tail.tail.headD false) (p.2.1.2.tail.tail.tail.headD false)
        (getDCount (p.2.1.1, (takeDrop (p.1, p.2.1.2.tail.tail.tail.tail)).1))
        (getDCount (p.2.1.1, (takeDrop (p.1, (takeDrop (p.1, p.2.1.2.tail.tail.tail.tail)).2)).1))) := by
    unfold evalLUT
    exact isPolyTime_or
      (isPolyTime_or
        (isPolyTime_or
          (isPolyTime_and (isPolyTime_and (isPolyTime_not_of hVA) (isPolyTime_not_of hVB)) hT00)
          (isPolyTime_and (isPolyTime_and (isPolyTime_not_of hVA) hVB) hT01))
        (isPolyTime_and (isPolyTime_and hVA (isPolyTime_not_of hVB)) hT10))
      (isPolyTime_and (isPolyTime_and hVA hVB) hT11)
  have hstep : IsPolyTime gateStepB2 := by
    unfold gateStepB2
    exact isPolyTime_pair (isPolyTime_snoc_of hW hOut) (isPolyTime_snd_of hTD2)
  have hfold : IsPolyTime (listFold gateStepB2) := by
    refine isPolyTime_listFold gateStepB2 hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) ?_
    intro uW ⟨w, c⟩ uS pf hp
    have hplen := prefix_length_le hp
    have hlen := length_listFold_gateStepB2 uW w c pf
    rcases hst : listFold gateStepB2 (uW, (w, c), pf) with ⟨w', c'⟩
    rw [hst] at hlen
    simp only [length_bitEncode_pair, length_bitEncode_listBool,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hlen ⊢
    omega
  unfold evalB2Circ
  have hUN : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.1) :=
    isPolyTime_fst_of isPolyTime_fst
  have hUS : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.1.2) :=
    isPolyTime_snd_of isPolyTime_fst
  have hCirc : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.1) :=
    isPolyTime_fst_of isPolyTime_snd
  have hX : IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × List Bool) => p.2.2) :=
    isPolyTime_snd_of isPolyTime_snd
  have hUW' := isPolyTime_append_of hUN hUS
  have hRes := isPolyTime_comp' (isPolyTime_pair hUW' (isPolyTime_pair (isPolyTime_pair hX hCirc) hUS)) hfold
  have hTDO := isPolyTime_comp' (isPolyTime_pair (isPolyTime_tail_of hUW') (isPolyTime_snd_of hRes))
    isPolyTime_takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_fst_of hRes) (isPolyTime_fst_of hTDO))
    isPolyTime_getDCount

/- ### Decoding any bitstring `c` into a valid `B₂` circuit of exact size `S` -/

/-- Clamp a gate's wire indices to `< base` (for `base > 0`) while preserving evaluation on any
wire list of length `base`. -/
def clampGate (base : ℕ) (f0 : Bool → Bool → Bool) (a b : ℕ) : B2Gate :=
  if a < base then
    if b < base then (f0, a, b)
    else (fun x _ => f0 x false, a, 0)
  else
    if b < base then (fun _ y => f0 false y, 0, b)
    else (fun _ _ => f0 false false, 0, 0)

lemma clampGate_valid {base : ℕ} (hbase : 0 < base) (f0 : Bool → Bool → Bool) (a b : ℕ) :
    (clampGate base f0 a b).2.1 < base ∧ (clampGate base f0 a b).2.2 < base := by
  unfold clampGate
  split_ifs <;> exact ⟨by assumption, by assumption⟩

lemma clampGate_eval {w : List Bool} (f0 : Bool → Bool → Bool) (a b : ℕ) :
    let g := clampGate w.length f0 a b
    g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) =
      f0 (w.getD a false) (w.getD b false) := by
  dsimp only
  unfold clampGate
  have hge : ∀ k, ¬ k < w.length → w.getD k false = false := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl
  split_ifs with ha hb hb'
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, hge b hb]
  · rw [hge a ha, List.getD_eq_getElem?_getD]
  · rw [hge a ha, hge b hb']

def decodeB2Gates (W base : ℕ) : ℕ → List Bool → List B2Gate × List Bool
  | 0, c => ([], c)
  | S + 1, c =>
      let t00 := c.headD false
      let c1 := c.tail
      let t01 := c1.headD false
      let c2 := c1.tail
      let t10 := c2.headD false
      let c3 := c2.tail
      let t11 := c3.headD false
      let c4 := c3.tail
      let a := (c4.take W).count true
      let c5 := c4.drop W
      let b := (c5.take W).count true
      let c6 := c5.drop W
      let g := clampGate base (evalLUT t00 t01 t10 t11) a b
      let r := decodeB2Gates W (base + 1) S c6
      (g :: r.1, r.2)

def decodeB2Circ (n S : ℕ) (c : List Bool) : B2Circuit :=
  let r := decodeB2Gates (n + S) n S c
  (r.1, (r.2.take (n + S - 1)).count true)

lemma length_decodeB2Gates (W base S : ℕ) (c : List Bool) :
    (decodeB2Gates W base S c).1.length = S := by
  induction S generalizing base c with
  | zero => rfl
  | succ S ih => simp [decodeB2Gates, ih]

lemma decodeB2Gates_valid (W base S : ℕ) (hbase : 0 < base) (c : List Bool) :
    ∀ i (hi : i < (decodeB2Gates W base S c).1.length),
      let g := (decodeB2Gates W base S c).1[i]
      g.2.1 < base + i ∧ g.2.2 < base + i := by
  induction S generalizing base c with
  | zero => intro i hi; simp [decodeB2Gates] at hi
  | succ S ih =>
      intro i hi
      cases i with
      | zero =>
          simp only [decodeB2Gates, List.getElem_cons_zero, Nat.add_zero]
          exact clampGate_valid hbase _ _ _
      | succ i =>
          simp only [decodeB2Gates, List.getElem_cons_succ]
          have h := ih (base + 1) (by omega) (((c.tail.tail.tail.tail).drop W).drop W) i (by
            simpa [decodeB2Gates] using hi)
          have heq : base + 1 + i = base + (i + 1) := by omega
          simpa [heq] using h

lemma decodeB2Circ_valid {n S : ℕ} (hn : 0 < n) (c : List Bool) :
    b2Valid n (decodeB2Circ n S c) := by
  refine ⟨?_, ?_⟩
  · dsimp only [decodeB2Circ]
    rw [length_decodeB2Gates]
    have hle : ((decodeB2Gates (n + S) n S c).2.take (n + S - 1)).count true ≤
        ((decodeB2Gates (n + S) n S c).2.take (n + S - 1)).length := List.count_le_length
    have htake : ((decodeB2Gates (n + S) n S c).2.take (n + S - 1)).length ≤ n + S - 1 :=
      List.length_take_le _ _
    omega
  · exact decodeB2Gates_valid (n + S) n S hn c

lemma decodeB2Circ_length (n S : ℕ) (c : List Bool) :
    (decodeB2Circ n S c).1.length = S :=
  length_decodeB2Gates (n + S) n S c

private lemma listFold_gateStepB2_eq_decodeB2Gates (uW w c uS : List Bool) :
    listFold gateStepB2 (uW, (w, c), uS) =
      (b2Wires (decodeB2Gates uW.length w.length uS.length c).1 w,
       (decodeB2Gates uW.length w.length uS.length c).2) := by
  induction uS generalizing w c with
  | nil => simp [listFold_nil, decodeB2Gates, b2Wires]
  | cons _ uS ih =>
      rw [listFold_cons]; dsimp only [gateStepB2]
      rw [takeDrop_eq, takeDrop_eq, getDCount_eq, getDCount_eq]
      let g := clampGate w.length
        (evalLUT (c.headD false) (c.tail.headD false)
          (c.tail.tail.headD false) (c.tail.tail.tail.headD false))
        ((c.tail.tail.tail.tail.take uW.length).count true)
        (((c.tail.tail.tail.tail.drop uW.length).take uW.length).count true)
      have hgeval : g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) =
          evalLUT (c.headD false) (c.tail.headD false)
            (c.tail.tail.headD false) (c.tail.tail.tail.headD false)
            (w.getD ((c.tail.tail.tail.tail.take uW.length).count true) false)
            (w.getD (((c.tail.tail.tail.tail.drop uW.length).take uW.length).count true) false) :=
        clampGate_eval _ _ _
      rw [← hgeval]
      rw [ih (w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)])]
      have hlen : (w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]).length = w.length + 1 := by
        simp
      rw [hlen]
      simp [decodeB2Gates, b2Wires, g]

lemma evalB2Circ_eq_b2Run (uN uS c x : List Bool) (hx : x.length = uN.length) :
    evalB2Circ ((uN, uS), (c, x)) = b2Run (decodeB2Circ uN.length uS.length c) x := by
  dsimp only [evalB2Circ, b2Run, decodeB2Circ]
  rw [listFold_gateStepB2_eq_decodeB2Gates, takeDrop_eq, getDCount_eq]
  have hW : (uN ++ uS).length = uN.length + uS.length := List.length_append
  have hWt : (uN ++ uS).tail.length = uN.length + uS.length - 1 := by simp
  rw [hW, hWt, hx, List.getD_eq_getElem?_getD]

/- ### Encoding any valid `B₂` circuit of size `≤ S` into fixed length `b2CircLen n S` -/

private def encodeWireIdx (W idx : ℕ) : List Bool :=
  List.replicate idx true ++ List.replicate (W - idx) false

private lemma length_encodeWireIdx {W idx : ℕ} (h : idx ≤ W) :
    (encodeWireIdx W idx).length = W := by
  simp [encodeWireIdx]; omega

private lemma count_encodeWireIdx (W idx : ℕ) :
    (encodeWireIdx W idx).count true = idx := by
  simp [encodeWireIdx, List.count_append, List.count_replicate]

private lemma take_encodeWireIdx_append {W idx : ℕ} (h : idx ≤ W) (rest : List Bool) :
    (encodeWireIdx W idx ++ rest).take W = encodeWireIdx W idx := by
  rw [List.take_append_of_le_length (by rw [length_encodeWireIdx h]),
    List.take_of_length_le (by rw [length_encodeWireIdx h])]

private lemma drop_encodeWireIdx_append {W idx : ℕ} (h : idx ≤ W) (rest : List Bool) :
    (encodeWireIdx W idx ++ rest).drop W = rest := by
  rw [List.drop_append_of_le_length (by rw [length_encodeWireIdx h]),
    List.drop_of_length_le (by rw [length_encodeWireIdx h]), List.nil_append]

private def encodeB2Gates (W : ℕ) : List B2Gate → List Bool
  | [] => []
  | (op, a, b) :: rest =>
      [op false false, op false true, op true false, op true true] ++
      encodeWireIdx W a ++ encodeWireIdx W b ++ encodeB2Gates W rest

private lemma length_encodeB2Gates {W : ℕ} {gs : List B2Gate}
    (hb : ∀ g ∈ gs, g.2.1 ≤ W ∧ g.2.2 ≤ W) :
    (encodeB2Gates W gs).length = gs.length * (4 + 2 * W) := by
  induction gs with
  | nil => simp [encodeB2Gates]
  | cons g gs ih =>
      rcases g with ⟨op, a, b⟩
      have h0 := hb (op, a, b) (by simp)
      have hrest : ∀ g' ∈ gs, g'.2.1 ≤ W ∧ g'.2.2 ≤ W := fun g' hg' => hb g' (by simp [hg'])
      simp only [encodeB2Gates, List.length_append, List.length_cons, List.length_nil,
        length_encodeWireIdx h0.1, length_encodeWireIdx h0.2, ih hrest]
      ring

/-- Pad a valid circuit of size `≤ S` to exact size `S` and encode it in `b2CircLen n S` bits. -/
def encodeB2Circ (n S : ℕ) (C : B2Circuit) : List Bool :=
  let pad : List B2Gate := List.replicate (S - C.1.length) (fun _ _ => false, 0, 0)
  encodeB2Gates (n + S) (C.1 ++ pad) ++ encodeWireIdx (n + S - 1) C.2

private lemma pad_gates_bound {n S : ℕ} {C : B2Circuit}
    (hv : b2Valid n C) (hlen : C.1.length ≤ S) :
    ∀ g ∈ C.1 ++ List.replicate (S - C.1.length) (fun _ _ => false, 0, 0),
      g.2.1 ≤ n + S ∧ g.2.2 ≤ n + S := by
  intro g hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · rcases List.mem_iff_getElem.mp hg1 with ⟨i, hi, rfl⟩
    have hgi := hv.2 i hi
    exact ⟨by omega, by omega⟩
  · rw [List.mem_replicate] at hg2
    rcases hg2 with ⟨_, rfl⟩
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

lemma length_encodeB2Circ {n S : ℕ} {C : B2Circuit}
    (hv : b2Valid n C) (hlen : C.1.length ≤ S) :
    (encodeB2Circ n S C).length = b2CircLen n S := by
  unfold encodeB2Circ b2CircLen
  rw [List.length_append, length_encodeB2Gates (pad_gates_bound hv hlen),
    length_encodeWireIdx (by have := hv.1; omega)]
  simp only [List.length_append, List.length_replicate]
  have hS : C.1.length + (S - C.1.length) = S := by omega
  rw [hS]

private lemma listFold_gateStepB2_encodeB2Gates (uW w : List Bool) (gs : List B2Gate)
    (rest uS : List Bool) (hS : uS.length = gs.length)
    (hb : ∀ g ∈ gs, g.2.1 ≤ uW.length ∧ g.2.2 ≤ uW.length) :
    listFold gateStepB2 (uW, (w, encodeB2Gates uW.length gs ++ rest), uS) =
      (b2Wires gs w, rest) := by
  induction gs generalizing w uS with
  | nil =>
      cases uS with
      | nil => simp [encodeB2Gates, listFold_nil, b2Wires]
      | cons _ _ => simp at hS
  | cons g gs ih =>
      cases uS with
      | nil => simp at hS
      | cons _ uS =>
          rcases g with ⟨op, a, b⟩
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hS
          have h0 := hb (op, a, b) (by simp)
          have hrest : ∀ g' ∈ gs, g'.2.1 ≤ uW.length ∧ g'.2.2 ≤ uW.length :=
            fun g' hg' => hb g' (by simp [hg'])
          rw [listFold_cons]; dsimp only [gateStepB2, encodeB2Gates]
          simp only [List.append_assoc, List.cons_append, List.nil_append,
            List.headD_cons, List.tail_cons]
          rw [takeDrop_eq, take_encodeWireIdx_append h0.1, drop_encodeWireIdx_append h0.1,
            takeDrop_eq, take_encodeWireIdx_append h0.2, drop_encodeWireIdx_append h0.2,
            getDCount_eq, getDCount_eq, count_encodeWireIdx, count_encodeWireIdx,
            evalLUT_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          rw [ih _ uS hS hrest]
          rfl

private lemma b2Wires_append (gs₁ gs₂ : List B2Gate) (x : List Bool) :
    b2Wires (gs₁ ++ gs₂) x = b2Wires gs₂ (b2Wires gs₁ x) := by
  simp [b2Wires, List.foldl_append]

private lemma b2Wires_length (gs : List B2Gate) (x : List Bool) :
    (b2Wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [b2Wires]
  | cons g gs ih =>
      simp only [b2Wires, List.foldl_cons, List.length_cons]
      rw [show List.foldl _ (x ++ [_]) gs = b2Wires gs (x ++ [_]) from rfl, ih]
      simp; omega

private lemma b2Wires_getElem?_prefix (gs : List B2Gate) (x : List Bool) {k : ℕ}
    (hk : k < x.length) :
    (b2Wires gs x)[k]? = x[k]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      simp only [b2Wires, List.foldl_cons]
      rw [show List.foldl _ (x ++ [_]) gs = b2Wires gs (x ++ [_]) from rfl]
      rw [ih (x ++ [_]) (by simp; omega)]
      exact List.getElem?_append_left hk

lemma evalB2Circ_encodeB2Circ {n S : ℕ} {C : B2Circuit}
    (hv : b2Valid n C) (hlen : C.1.length ≤ S)
    {uN uS x : List Bool} (huN : uN.length = n) (huS : uS.length = S) (hx : x.length = n) :
    evalB2Circ ((uN, uS), (encodeB2Circ n S C, x)) = b2Run C x := by
  dsimp only [evalB2Circ, encodeB2Circ]
  have hW : (uN ++ uS).length = n + S := by simp [huN, huS]
  have hWt : (uN ++ uS).tail.length = n + S - 1 := by simp [huN, huS]
  have hpadLen : (C.1 ++ List.replicate (S - C.1.length) (fun _ _ => false, 0, 0)).length = S := by
    simp; omega
  have hbound : ∀ g ∈ C.1 ++ List.replicate (S - C.1.length) (fun _ _ => false, 0, 0),
      g.2.1 ≤ (uN ++ uS).length ∧ g.2.2 ≤ (uN ++ uS).length := by
    rw [hW]; exact pad_gates_bound hv hlen
  have hfold := listFold_gateStepB2_encodeB2Gates (uN ++ uS) x
    (C.1 ++ List.replicate (S - C.1.length) (fun _ _ => false, 0, 0))
    (encodeWireIdx (n + S - 1) C.2) uS (by rw [huS, hpadLen]) hbound
  rw [hW] at hfold
  rw [hfold, takeDrop_eq, hWt,
    List.take_of_length_le (by rw [length_encodeWireIdx (by have := hv.1; omega)]),
    getDCount_eq, count_encodeWireIdx, b2Wires_append]
  have hlt : C.2 < (b2Wires C.1 x).length := by
    rw [b2Wires_length, hx]; exact hv.1
  rw [List.getD_eq_getElem?_getD, b2Wires_getElem?_prefix _ _ hlt]
  rfl

/-- Unary encoding of `b2CircLen uN.length uS.length`. -/
def uB2CircLen (p : List Bool × List Bool) : List Bool :=
  let uW := p.1 ++ p.2
  unaryMul (p.2, true :: true :: true :: true :: (uW ++ uW)) ++ uW.tail

lemma length_uB2CircLen (uN uS : List Bool) :
    (uB2CircLen (uN, uS)).length = b2CircLen uN.length uS.length := by
  simp only [uB2CircLen, b2CircLen, List.length_append, length_unaryMul,
    List.length_cons, List.length_tail]
  have hw : uN.length + uS.length + (uN.length + uS.length) + 1 + 1 + 1 + 1 =
      4 + 2 * (uN.length + uS.length) := by omega
  rw [hw]

theorem isPolyTime_uB2CircLen : IsPolyTime uB2CircLen := by
  unfold uB2CircLen
  have hUW := isPolyTime_append_of (isPolyTime_fst (α := List Bool) (β := List Bool))
    (isPolyTime_snd (α := List Bool) (β := List Bool))
  have hWidth :=
    isPolyTime_cons_of (isPolyTime_const true)
      (isPolyTime_cons_of (isPolyTime_const true)
        (isPolyTime_cons_of (isPolyTime_const true)
          (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_append_of hUW hUW))))
  exact isPolyTime_append_of
    (isPolyTime_comp' (isPolyTime_pair isPolyTime_snd hWidth) isPolyTime_unaryMul)
    (isPolyTime_tail_of hUW)

end B2Circuits

/- ## Section 6: The Two NP Languages (`L_disagree` and `L_ext_circ`) -/

section NPLanguages

/-- Verifier for `L_disagree`: does there exist `w < jBits` (big-endian) where `c` and `c'` disagree? -/
def R_disagree (p : List Bool × List Bool) : Bool :=
  let u := unpack5 p.1
  let uN := u.2.1.1
  let uS := u.2.1.2
  let jBits := u.2.2.1
  let c := u.2.2.2.1
  let c' := u.2.2.2.2
  let w := p.2
  u.1 && listLenEq (w, uN) && listLenEq (jBits, uN) && ltBitsBE (w, jBits) &&
    !(evalB2Circ ((uN, uS), (c, w)) == evalB2Circ ((uN, uS), (c', w)))

theorem isPolyTime_R_disagree : IsPolyTime R_disagree := by
  have hU := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) isPolyTime_unpack5
  have hOk := isPolyTime_fst_of hU
  have hPay := isPolyTime_snd_of hU
  have hUN := isPolyTime_fst_of (isPolyTime_fst_of hPay)
  have hUS := isPolyTime_snd_of (isPolyTime_fst_of hPay)
  have hJ := isPolyTime_fst_of (isPolyTime_snd_of hPay)
  have hC := isPolyTime_fst_of (isPolyTime_snd_of (isPolyTime_snd_of hPay))
  have hC' := isPolyTime_snd_of (isPolyTime_snd_of (isPolyTime_snd_of hPay))
  have hW : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have hE1 := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_pair hUN hUS) (isPolyTime_pair hC hW)) isPolyTime_evalB2Circ
  have hE2 := isPolyTime_comp'
    (isPolyTime_pair (isPolyTime_pair hUN hUS) (isPolyTime_pair hC' hW)) isPolyTime_evalB2Circ
  unfold R_disagree
  exact isPolyTime_and
    (isPolyTime_and
      (isPolyTime_and
        (isPolyTime_and hOk (isPolyTime_comp' (isPolyTime_pair hW hUN) isPolyTime_listLenEq))
        (isPolyTime_comp' (isPolyTime_pair hJ hUN) isPolyTime_listLenEq))
      (isPolyTime_comp' (isPolyTime_pair hW hJ) isPolyTime_ltBitsBE))
    (isPolyTime_not_of (isPolyTime_beq_bool hE1 hE2))

noncomputable def L_disagree : DecisionProblem := fun x => by
  classical exact decide (∃ w : List Bool, w.length ≤ x.length ∧ R_disagree (x, w) = true)

theorem L_disagree_mem_NP : L_disagree ∈ ComplexityTheory.NP := by
  refine ⟨Polynomial.X, R_disagree, isPolyTime_R_disagree, fun x => ?_⟩
  simp [L_disagree]

lemma L_disagree_pack5_false_iff (uN uS jBits c c' : List Bool) (hj : jBits.length = uN.length) :
    L_disagree (pack5 ((uN, uS), (jBits, (c, c')))) = false ↔
      ∀ i < valBE jBits,
        evalB2Circ ((uN, uS), (c, natToBitsBE uN.length i)) =
          evalB2Circ ((uN, uS), (c', natToBitsBE uN.length i)) := by
  have hlenUN : uN.length ≤ (pack5 ((uN, uS), (jBits, (c, c')))).length := by
    have h := unpack5_uN_le (pack5 ((uN, uS), (jBits, (c, c'))))
    rw [unpack5_pack5] at h; exact h
  simp only [L_disagree, decide_eq_false_iff_not]
  constructor
  · intro hno i hi
    by_contra hne
    apply hno
    refine ⟨natToBitsBE uN.length i, by rw [length_natToBitsBE]; exact hlenUN, ?_⟩
    have hi2 : i < 2 ^ uN.length := lt_trans hi (by rw [← hj]; exact valBE_lt_two_pow jBits)
    have hlenW : (natToBitsBE uN.length i).length = uN.length := length_natToBitsBE uN.length i
    simp only [R_disagree, unpack5_pack5, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, listLenEq_iff, ltBitsBE_iff (hlenW.trans hj.symm),
      valBE_natToBitsBE hi2]
    exact ⟨⟨⟨hlenW, hj⟩, hi⟩, hne⟩
  · intro hall
    rintro ⟨w, _, hR⟩
    simp only [R_disagree, unpack5_pack5, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, listLenEq_iff] at hR
    rcases hR with ⟨⟨⟨hwlen, _⟩, hlt⟩, hne⟩
    rw [ltBitsBE_iff (hwlen.trans hj.symm)] at hlt
    have heq := hall (valBE w) hlt
    rw [← hwlen, natToBitsBE_valBE] at heq
    exact hne heq

/-- Pack the 9 arguments for `L_ext_circ`:
`((uN, uS), ((uM1, uS1), (cAgree, (jBits, (c, (b, pf))))))`. -/
def packExt (uN uS uM1 uS1 cAgree jBits c : List Bool) (b : Bool) (pf : List Bool) : List Bool :=
  delimit uN ++ delimit uS ++ delimit uM1 ++ delimit uS1 ++
    delimit cAgree ++ delimit jBits ++ delimit c ++ [b] ++ pf

lemma length_packExt (uN uS uM1 uS1 cAgree jBits c : List Bool) (b : Bool) (pf : List Bool) :
    (packExt uN uS uM1 uS1 cAgree jBits c b pf).length =
      (2 * uN.length + 1) + (2 * uS.length + 1) + (2 * uM1.length + 1) +
      (2 * uS1.length + 1) + (2 * cAgree.length + 1) + (2 * jBits.length + 1) +
      (2 * c.length + 1) + 1 + pf.length := by
  simp only [packExt, List.length_append, length_delimit, List.length_singleton]

abbrev ExtPayload :=
  (List Bool × List Bool) × ((List Bool × List Bool) × (List Bool × (List Bool × (List Bool × (Bool × List Bool)))))

def unpackExt (x : List Bool) : Bool × ExtPayload :=
  let r1 := popBlock x
  let r2 := popBlock r1.2.2
  let r3 := popBlock r2.2.2
  let r4 := popBlock r3.2.2
  let r5 := popBlock r4.2.2
  let r6 := popBlock r5.2.2
  let r7 := popBlock r6.2.2
  let rem := r7.2.2
  (r1.1 && r2.1 && r3.1 && r4.1 && r5.1 && r6.1 && r7.1 && !rem.isEmpty,
   ((r1.2.1, r2.2.1), ((r3.2.1, r4.2.1), (r5.2.1, (r6.2.1, (r7.2.1, (rem.headD false, rem.tail)))))))

lemma unpackExt_packExt (uN uS uM1 uS1 cAgree jBits c : List Bool) (b : Bool) (pf : List Bool) :
    unpackExt (packExt uN uS uM1 uS1 cAgree jBits c b pf) =
      (true, ((uN, uS), ((uM1, uS1), (cAgree, (jBits, (c, (b, pf))))))) := by
  unfold unpackExt packExt
  simp only [List.append_assoc, popBlock_delimit_append, Bool.true_and,
    List.cons_append, List.nil_append, List.isEmpty_cons, Bool.not_false,
    List.headD_cons, List.tail_cons]

lemma unpackExt_uN_uS_le (x : List Bool) :
    (unpackExt x).2.1.1.length ≤ x.length ∧ (unpackExt x).2.1.2.length ≤ x.length := by
  dsimp only [unpackExt]
  have h1 := length_popBlock_le x
  have h2 := length_popBlock_le (popBlock x).2.2
  exact ⟨by omega, by omega⟩

theorem isPolyTime_unpackExt : IsPolyTime unpackExt := by
  have h1 : IsPolyTime popBlock := isPolyTime_popBlock
  have h2 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h1)) isPolyTime_popBlock
  have h3 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h2)) isPolyTime_popBlock
  have h4 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h3)) isPolyTime_popBlock
  have h5 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h4)) isPolyTime_popBlock
  have h6 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h5)) isPolyTime_popBlock
  have h7 := isPolyTime_comp' (isPolyTime_snd_of (isPolyTime_snd_of h6)) isPolyTime_popBlock
  have hRem := isPolyTime_snd_of (isPolyTime_snd_of h7)
  unfold unpackExt
  exact isPolyTime_pair
    (isPolyTime_and
      (isPolyTime_and
        (isPolyTime_and
          (isPolyTime_and
            (isPolyTime_and
              (isPolyTime_and
                (isPolyTime_and (isPolyTime_fst_of h1) (isPolyTime_fst_of h2))
                (isPolyTime_fst_of h3))
              (isPolyTime_fst_of h4))
            (isPolyTime_fst_of h5))
          (isPolyTime_fst_of h6))
        (isPolyTime_fst_of h7))
      (isPolyTime_not_of (isPolyTime_isEmpty_of hRem)))
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h1)) (isPolyTime_fst_of (isPolyTime_snd_of h2)))
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h3)) (isPolyTime_fst_of (isPolyTime_snd_of h4)))
        (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h5))
          (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h6))
            (isPolyTime_pair (isPolyTime_fst_of (isPolyTime_snd_of h7))
              (isPolyTime_pair (isPolyTime_headD_of hRem) (isPolyTime_tail_of hRem)))))))

/-- Verifier for `L_ext_circ`: witness `w` extends `pf` to a length-`b2CircLen n S` circuit
accepted by the provided agreement circuit `cAgree` against `c` on `< jBits` and outputting `b` on `jBits`. -/
def R_ext_circ (p : List Bool × List Bool) : Bool :=
  let u := unpackExt p.1
  let uN := u.2.1.1
  let uS := u.2.1.2
  let uM1 := u.2.2.1.1
  let uS1 := u.2.2.1.2
  let cAgree := u.2.2.2.1
  let jBits := u.2.2.2.2.1
  let c := u.2.2.2.2.2.1
  let b := u.2.2.2.2.2.2.1
  let pf := u.2.2.2.2.2.2.2
  let w := p.2
  u.1 && listLenEq (jBits, uN) && listLenEq (w, uB2CircLen (uN, uS)) &&
    listIsPrefix (pf, w) &&
    evalB2Circ ((uM1, uS1), (cAgree, pack5 ((uN, uS), (jBits, (c, w))))) &&
    (evalB2Circ ((uN, uS), (w, jBits)) == b)

theorem isPolyTime_R_ext_circ : IsPolyTime R_ext_circ := by
  have hU := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) isPolyTime_unpackExt
  have hOk := isPolyTime_fst_of hU
  have hPay := isPolyTime_snd_of hU
  have hNS := isPolyTime_fst_of hPay
  have hUN := isPolyTime_fst_of hNS
  have hUS := isPolyTime_snd_of hNS
  have hR1 := isPolyTime_snd_of hPay
  have hMS1 := isPolyTime_fst_of hR1
  have hR2 := isPolyTime_snd_of hR1
  have hCA := isPolyTime_fst_of hR2
  have hR3 := isPolyTime_snd_of hR2
  have hJ := isPolyTime_fst_of hR3
  have hR4 := isPolyTime_snd_of hR3
  have hC := isPolyTime_fst_of hR4
  have hBP := isPolyTime_snd_of hR4
  have hB := isPolyTime_fst_of hBP
  have hPf := isPolyTime_snd_of hBP
  have hW : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have hCL := isPolyTime_comp' hNS isPolyTime_uB2CircLen
  have hPack5 := isPolyTime_comp'
    (isPolyTime_pair hNS (isPolyTime_pair hJ (isPolyTime_pair hC hW))) isPolyTime_pack5
  have hAgree := isPolyTime_comp'
    (isPolyTime_pair hMS1 (isPolyTime_pair hCA hPack5)) isPolyTime_evalB2Circ
  have hEval := isPolyTime_comp'
    (isPolyTime_pair hNS (isPolyTime_pair hW hJ)) isPolyTime_evalB2Circ
  unfold R_ext_circ
  exact isPolyTime_and
    (isPolyTime_and
      (isPolyTime_and
        (isPolyTime_and
          (isPolyTime_and hOk (isPolyTime_comp' (isPolyTime_pair hJ hUN) isPolyTime_listLenEq))
          (isPolyTime_comp' (isPolyTime_pair hW hCL) isPolyTime_listLenEq))
        (isPolyTime_comp' (isPolyTime_pair hPf hW) isPolyTime_listIsPrefix))
      hAgree)
    (isPolyTime_beq_bool hEval hB)

noncomputable def extPoly : Polynomial ℕ := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X

noncomputable def L_ext_circ : DecisionProblem := fun x => by
  classical exact decide (∃ w : List Bool, w.length ≤ extPoly.eval x.length ∧ R_ext_circ (x, w) = true)

theorem L_ext_circ_mem_NP : L_ext_circ ∈ ComplexityTheory.NP := by
  refine ⟨extPoly, R_ext_circ, isPolyTime_R_ext_circ, fun x => ?_⟩
  simp [L_ext_circ]

lemma b2CircLen_le_extPoly {n S L : ℕ} (hn : n ≤ L) (hS : S ≤ L) :
    b2CircLen n S ≤ extPoly.eval L := by
  simp only [b2CircLen, extPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  have h1 : n + S - 1 ≤ n + S := Nat.sub_le _ _
  nlinarith

lemma L_ext_circ_packExt_iff (uN uS uM1 uS1 cAgree jBits c : List Bool) (b : Bool) (pf : List Bool)
    (hj : jBits.length = uN.length) :
    L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits c b pf) = true ↔
      ∃ w : List Bool, w.length = b2CircLen uN.length uS.length ∧ pf <+: w ∧
        evalB2Circ ((uM1, uS1), (cAgree, pack5 ((uN, uS), (jBits, (c, w))))) = true ∧
        evalB2Circ ((uN, uS), (w, jBits)) = b := by
  have hNS := unpackExt_uN_uS_le (packExt uN uS uM1 uS1 cAgree jBits c b pf)
  rw [unpackExt_packExt] at hNS
  simp only [L_ext_circ, decide_eq_true_eq]
  constructor
  · rintro ⟨w, _, hR⟩
    simp only [R_ext_circ, unpackExt_packExt, Bool.true_and, Bool.and_eq_true,
      listLenEq_iff, length_uB2CircLen, listIsPrefix_iff, beq_iff_eq] at hR
    rcases hR with ⟨⟨⟨⟨_, hwl⟩, hpf⟩, hag⟩, hev⟩
    exact ⟨w, hwl, hpf, hag, hev⟩
  · rintro ⟨w, hwl, hpf, hag, hev⟩
    refine ⟨w, by rw [hwl]; exact b2CircLen_le_extPoly hNS.1 hNS.2, ?_⟩
    simp only [R_ext_circ, unpackExt_packExt, Bool.true_and, Bool.and_eq_true,
      listLenEq_iff, length_uB2CircLen, listIsPrefix_iff, beq_iff_eq]
    exact ⟨⟨⟨⟨hj, hwl⟩, hpf⟩, hag⟩, hev⟩

end NPLanguages

/- ## Section 7: `B₂` Circuit Composition & Non-Uniform Streaming Circuit -/

section StreamingCircuit

/-- Validity of a bare gate sequence on `N` inputs. -/
def gatesValid (N : ℕ) (gs : List B2Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < N + i ∧ gs[i].2.2 < N + i

lemma gatesValid_snoc {N : ℕ} {gs : List B2Gate} (hv : gatesValid N gs)
    {op : Bool → Bool → Bool} {a b : ℕ} (ha : a < N + gs.length) (hb : b < N + gs.length) :
    gatesValid N (gs ++ [(op, a, b)]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hv i hlt
  · have hiEq : i = gs.length := by omega
    subst hiEq
    rw [List.getElem_append_right (le_refl _)]
    simp [ha, hb]

lemma b2Wires_snoc_last (gs : List B2Gate) (x : List Bool) (op : Bool → Bool → Bool) (a b : ℕ) :
    (b2Wires (gs ++ [(op, a, b)]) x)[x.length + gs.length]?.getD false =
      op ((b2Wires gs x)[a]?.getD false) ((b2Wires gs x)[b]?.getD false) := by
  rw [b2Wires_append]
  have hstep : b2Wires [(op, a, b)] (b2Wires gs x) =
      b2Wires gs x ++ [op ((b2Wires gs x)[a]?.getD false) ((b2Wires gs x)[b]?.getD false)] := rfl
  rw [hstep]
  have hlen : (b2Wires gs x).length = x.length + gs.length := b2Wires_length gs x
  rw [← hlen, List.getElem?_append_right (le_refl _)]
  simp

/-- Remap a wire index of a subcircuit `D` on `k` inputs into a host circuit whose existing wire
count is `base`, routing inputs `0..k-1` through `φ`. -/
def remapIdx (k base : ℕ) (φ : List ℕ) (u : ℕ) : ℕ :=
  if u < k then φ.getD u 0 else base + (u - k)

def remapGates (k base : ℕ) (φ : List ℕ) (ds : List B2Gate) : List B2Gate :=
  ds.map (fun g => (g.1, remapIdx k base φ g.2.1, remapIdx k base φ g.2.2))

lemma length_remapGates (k base : ℕ) (φ : List ℕ) (ds : List B2Gate) :
    (remapGates k base φ ds).length = ds.length := by
  simp [remapGates]

lemma remapIdx_lt {k base i : ℕ} {φ : List ℕ} (hφlen : φ.length = k)
    (hφb : ∀ u ∈ φ, u < base) {u : ℕ} (hu : u < k + i) :
    remapIdx k base φ u < base + i := by
  unfold remapIdx
  split_ifs with h
  · have hlt : u < φ.length := by omega
    have hmem : φ[u] ∈ φ := List.getElem_mem hlt
    have hval : φ.getD u 0 = φ[u] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hval]
    exact lt_of_lt_of_le (hφb _ hmem) (Nat.le_add_right _ _)
  · omega

lemma gatesValid_append_remap {N : ℕ} {gs ds : List B2Gate} {φ : List ℕ}
    (hvG : gatesValid N gs) (hvD : gatesValid φ.length ds)
    (hφb : ∀ u ∈ φ, u < N + gs.length) :
    gatesValid N (gs ++ remapGates φ.length (N + gs.length) φ ds) := by
  intro i hi
  rw [List.length_append, length_remapGates] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hvG i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hj : i - gs.length < ds.length := by omega
    simp only [remapGates, List.getElem_map]
    have hgd := hvD (i - gs.length) hj
    have heq : N + gs.length + (i - gs.length) = N + i := by omega
    rw [← heq]
    exact ⟨remapIdx_lt rfl hφb hgd.1, remapIdx_lt rfl hφb hgd.2⟩

private lemma b2Wires_remapGates_eval (w : List Bool) (φ : List ℕ)
    (hφb : ∀ u ∈ φ, u < w.length) (ds : List B2Gate) :
    let subIn := φ.map (fun u => w[u]?.getD false)
    ∀ u < φ.length + ds.length,
      (b2Wires (remapGates φ.length w.length φ ds) w)[remapIdx φ.length w.length φ u]?.getD false =
        (b2Wires ds subIn)[u]?.getD false := by
  intro subIn
  induction ds using List.reverseRecOn with
  | nil =>
      intro u hu
      simp only [List.length_nil, Nat.add_zero] at hu
      simp only [remapGates, List.map_nil, b2Wires, List.foldl_nil, remapIdx, hu, ↓reduceIte]
      have hlt : u < φ.length := hu
      have hget : φ.getD u 0 = φ[u] := by simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget]
      simp [subIn, hlt]
  | append_singleton ds g ih =>
      rcases g with ⟨op, a, b⟩
      intro u hu
      have hmap : remapGates φ.length w.length φ (ds ++ [(op, a, b)]) =
          remapGates φ.length w.length φ ds ++
          [(op, remapIdx φ.length w.length φ a, remapIdx φ.length w.length φ b)] := by
        simp [remapGates]
      rw [hmap]
      simp only [List.length_append, List.length_singleton] at hu
      by_cases hlt : u < φ.length + ds.length
      · have hidxLt : remapIdx φ.length w.length φ u <
            (b2Wires (remapGates φ.length w.length φ ds) w).length := by
          rw [b2Wires_length, length_remapGates]
          exact remapIdx_lt rfl hφb hlt
        have huLt : u < (b2Wires ds subIn).length := by
          rw [b2Wires_length]; simpa [subIn] using hlt
        rw [b2Wires_append, b2Wires_getElem?_prefix _ _ hidxLt,
          b2Wires_append, b2Wires_getElem?_prefix _ _ huLt]
        exact ih u hlt
      · have huEq : u = φ.length + ds.length := by omega
        subst huEq
        have hidx : remapIdx φ.length w.length φ (φ.length + ds.length) =
            w.length + (remapGates φ.length w.length φ ds).length := by
          simp [remapIdx, length_remapGates]
        rw [hidx, b2Wires_snoc_last]
        have hsubLen : subIn.length = φ.length := by simp [subIn]
        have hrhs : (b2Wires (ds ++ [(op, a, b)]) subIn)[φ.length + ds.length]?.getD false =
            op ((b2Wires ds subIn)[a]?.getD false) ((b2Wires ds subIn)[b]?.getD false) := by
          rw [← hsubLen, b2Wires_snoc_last]
        rw [hrhs]
        have hga : (b2Wires (remapGates φ.length w.length φ ds) w)[remapIdx φ.length w.length φ a]?.getD false =
            (b2Wires ds subIn)[a]?.getD false := by
          by_cases ha : a < φ.length + ds.length
          · exact ih a ha
          · have h1 : ¬ remapIdx φ.length w.length φ a < (b2Wires (remapGates φ.length w.length φ ds) w).length := by
              rw [b2Wires_length, length_remapGates]; unfold remapIdx; split_ifs <;> omega
            have h2 : ¬ a < (b2Wires ds subIn).length := by
              rw [b2Wires_length, hsubLen]; omega
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h1),
              List.getElem?_eq_none (Nat.le_of_not_lt h2)]
        have hgb : (b2Wires (remapGates φ.length w.length φ ds) w)[remapIdx φ.length w.length φ b]?.getD false =
            (b2Wires ds subIn)[b]?.getD false := by
          by_cases hb : b < φ.length + ds.length
          · exact ih b hb
          · have h1 : ¬ remapIdx φ.length w.length φ b < (b2Wires (remapGates φ.length w.length φ ds) w).length := by
              rw [b2Wires_length, length_remapGates]; unfold remapIdx; split_ifs <;> omega
            have h2 : ¬ b < (b2Wires ds subIn).length := by
              rw [b2Wires_length, hsubLen]; omega
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h1),
              List.getElem?_eq_none (Nat.le_of_not_lt h2)]
        rw [hga, hgb]

/-- Embed a valid subcircuit `D` onto gate list `gs`, routing `D`'s inputs from wire indices `φ`. -/
def embedCirc (N : ℕ) (gs : List B2Gate) (D : B2Circuit) (φ : List ℕ) : List B2Gate × ℕ :=
  (gs ++ remapGates φ.length (N + gs.length) φ D.1,
   remapIdx φ.length (N + gs.length) φ D.2)

lemma embedCirc_spec {N : ℕ} {gs : List B2Gate} {D : B2Circuit} {φ : List ℕ}
    (hvG : gatesValid N gs) (hvD : b2Valid φ.length D)
    (hφb : ∀ u ∈ φ, u < N + gs.length) :
    let r := embedCirc N gs D φ
    r.1.length = gs.length + D.1.length ∧
    gatesValid N r.1 ∧
    r.2 < N + r.1.length ∧
    (∀ x : List Bool, x.length = N →
      (b2Wires r.1 x)[r.2]?.getD false =
        b2Run D (φ.map (fun u => (b2Wires gs x)[u]?.getD false))) := by
  refine ⟨by simp [embedCirc, length_remapGates],
    gatesValid_append_remap hvG hvD.2 hφb,
    by
      simp only [embedCirc, List.length_append, length_remapGates, ← Nat.add_assoc]
      exact remapIdx_lt rfl hφb hvD.1,
    fun x hx => ?_⟩
  dsimp only [embedCirc, b2Run]
  rw [b2Wires_append]
  have hwLen : (b2Wires gs x).length = N + gs.length := by rw [b2Wires_length, hx]
  have hφw : ∀ u ∈ φ, u < (b2Wires gs x).length := by rw [hwLen]; exact hφb
  rw [← hwLen]
  exact b2Wires_remapGates_eval (b2Wires gs x) φ hφw D.1 D.2 hvD.1

/-- Build the wire-index list for `delimit` applied to existing wires `us`. -/
def delimitWires (wT wF : ℕ) : List ℕ → List ℕ
  | [] => [wF]
  | u :: us => wT :: u :: delimitWires wT wF us

lemma length_delimitWires (wT wF : ℕ) (us : List ℕ) :
    (delimitWires wT wF us).length = 2 * us.length + 1 := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [delimitWires, ih]; omega

lemma mem_delimitWires {wT wF B : ℕ} {us : List ℕ}
    (hT : wT < B) (hF : wF < B) (hus : ∀ u ∈ us, u < B) :
    ∀ v ∈ delimitWires wT wF us, v < B := by
  induction us with
  | nil => intro v hv; simp [delimitWires] at hv; subst hv; exact hF
  | cons u us ih =>
      intro v hv
      simp only [delimitWires, List.mem_cons] at hv
      rcases hv with rfl | rfl | hrest
      · exact hT
      · exact hus v (by simp)
      · exact ih (fun x hx => hus x (by simp [hx])) v hrest

lemma map_delimitWires (wT wF : ℕ) (wires : List Bool)
    (hT : wires[wT]?.getD false = true) (hF : wires[wF]?.getD false = false)
    (us : List ℕ) :
    (delimitWires wT wF us).map (fun u => wires[u]?.getD false) =
      delimit (us.map (fun u => wires[u]?.getD false)) := by
  induction us with
  | nil => simp [delimitWires, delimit, hF]
  | cons u us ih => simp [delimitWires, delimit, hT, ih]

/-- Build constant-bit wire indices using `wT` (constant true) and `wF` (constant false). -/
def constWires (wT wF : ℕ) (l : List Bool) : List ℕ :=
  l.map (fun b => if b then wT else wF)

lemma length_constWires (wT wF : ℕ) (l : List Bool) :
    (constWires wT wF l).length = l.length := by
  simp [constWires]

lemma mem_constWires {wT wF B : ℕ} (hT : wT < B) (hF : wF < B) (l : List Bool) :
    ∀ v ∈ constWires wT wF l, v < B := by
  intro v hv
  simp only [constWires, List.mem_map] at hv
  rcases hv with ⟨b, _, rfl⟩
  cases b <;> simpa

lemma map_constWires (wT wF : ℕ) (wires : List Bool)
    (hT : wires[wT]?.getD false = true) (hF : wires[wF]?.getD false = false)
    (l : List Bool) :
    (constWires wT wF l).map (fun u => wires[u]?.getD false) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b
      · change wires[wF]?.getD false :: (constWires wT wF l).map (fun u => wires[u]?.getD false) = false :: l
        rw [hF, ih]
      · change wires[wT]?.getD false :: (constWires wT wF l).map (fun u => wires[u]?.getD false) = true :: l
        rw [hT, ih]

/-- Wire-index layout matching `packExt uN uS uM1 uS1 cAgree jBits c b pf`. -/
def extQueryWires (wT wF : ℕ) (uN uS uM1 uS1 cAgree jBits : List Bool)
    (cWires : List ℕ) (bWire : ℕ) (pfWires : List ℕ) : List ℕ :=
  delimitWires wT wF (constWires wT wF uN) ++
  delimitWires wT wF (constWires wT wF uS) ++
  delimitWires wT wF (constWires wT wF uM1) ++
  delimitWires wT wF (constWires wT wF uS1) ++
  delimitWires wT wF (constWires wT wF cAgree) ++
  delimitWires wT wF (constWires wT wF jBits) ++
  delimitWires wT wF cWires ++ [bWire] ++ pfWires

lemma length_extQueryWires (wT wF : ℕ) (uN uS uM1 uS1 cAgree jBits : List Bool)
    (cWires : List ℕ) (bWire : ℕ) (pfWires : List ℕ) :
    (extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires bWire pfWires).length =
      (2 * uN.length + 1) + (2 * uS.length + 1) + (2 * uM1.length + 1) +
      (2 * uS1.length + 1) + (2 * cAgree.length + 1) + (2 * jBits.length + 1) +
      (2 * cWires.length + 1) + 1 + pfWires.length := by
  simp only [extQueryWires, List.length_append, length_delimitWires, length_constWires,
    List.length_singleton]

lemma mem_extQueryWires {wT wF B : ℕ} (hT : wT < B) (hF : wF < B)
    (uN uS uM1 uS1 cAgree jBits : List Bool) {cWires pfWires : List ℕ} {bWire : ℕ}
    (hc : ∀ u ∈ cWires, u < B) (hb : bWire < B) (hpf : ∀ u ∈ pfWires, u < B) :
    ∀ v ∈ extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires bWire pfWires, v < B := by
  intro v hv
  unfold extQueryWires at hv
  simp only [List.mem_append, List.mem_singleton] at hv
  rcases hv with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h1
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h2
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h3
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h4
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h5
  · exact mem_delimitWires hT hF (mem_constWires hT hF _) _ h6
  · exact mem_delimitWires hT hF hc _ h7
  · subst h8; exact hb
  · exact hpf _ h9

lemma map_extQueryWires (wT wF : ℕ) (wires : List Bool)
    (hT : wires[wT]?.getD false = true) (hF : wires[wF]?.getD false = false)
    (uN uS uM1 uS1 cAgree jBits : List Bool)
    (cWires : List ℕ) (bWire : ℕ) (pfWires : List ℕ) :
    (extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires bWire pfWires).map
        (fun u => wires[u]?.getD false) =
      packExt uN uS uM1 uS1 cAgree jBits
        (cWires.map (fun u => wires[u]?.getD false))
        (wires[bWire]?.getD false)
        (pfWires.map (fun u => wires[u]?.getD false)) := by
  simp only [extQueryWires, packExt, List.map_append, List.map_singleton,
    map_delimitWires wT wF wires hT hF, map_constWires wT wF wires hT hF]

/-- Build the `L_c`-bit prefix-search circuit finding a witness `c'` bit-by-bit. -/
def buildSearchBits (N wT wF : ℕ) (uN uS uM1 uS1 cAgree jBits : List Bool)
    (E : ℕ → B2Circuit) (cWires : List ℕ) (bWire : ℕ) :
    ℕ → List B2Gate → List ℕ → List B2Gate × List ℕ
  | 0, gs, pfWires => (gs, pfWires)
  | k + 1, gs, pfWires =>
      let res := buildSearchBits N wT wF uN uS uM1 uS1 cAgree jBits E cWires bWire k gs pfWires
      let gs1 := res.1
      let pf1 := res.2
      let qWires := extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires bWire (pf1 ++ [wF])
      let emb := embedCirc N gs1 (E (pf1.length + 1)) qWires
      let bitWire := N + emb.1.length
      let gs2 := emb.1 ++ [(fun a _ => !a, emb.2, 0)]
      (gs2, pf1 ++ [bitWire])

/-- Exact target query length for `L_ext_circ` at prefix length `k`. -/
def extQueryLen (n S M1 S1 Lc k : ℕ) : ℕ :=
  (2 * n + 1) + (2 * S + 1) + (2 * M1 + 1) + (2 * S1 + 1) +
  (2 * b2CircLen M1 S1 + 1) + (2 * n + 1) + (2 * Lc + 1) + 1 + k

/-- Property preserved across the bit-by-bit search loop. -/
private lemma buildSearchBits_spec
    {N wT wF n S M1 S1 S2 : ℕ} (_hN : 0 < N)
    {uN uS uM1 uS1 cAgree jBits : List Bool}
    (huN : uN.length = n) (huS : uS.length = S)
    (huM1 : uM1.length = M1) (huS1 : uS1.length = S1)
    (hcAg : cAgree.length = b2CircLen M1 S1) (hj : jBits.length = n)
    {E : ℕ → B2Circuit}
    (hEValid : ∀ k ≤ b2CircLen n S, b2Valid (extQueryLen n S M1 S1 (b2CircLen n S) k) (E k))
    (hESize : ∀ k ≤ b2CircLen n S, (E k).1.length ≤ S2)
    (hECorr : ∀ k ≤ b2CircLen n S, ∀ z : List Bool,
      z.length = extQueryLen n S M1 S1 (b2CircLen n S) k → b2Run (E k) z = L_ext_circ z)
    {cWires : List ℕ} (hcLen : cWires.length = b2CircLen n S) {bWire : ℕ}
    (gs0 : List B2Gate) (hv0 : gatesValid N gs0)
    (hT0 : wT < N + gs0.length) (hF0 : wF < N + gs0.length)
    (hc0 : ∀ u ∈ cWires, u < N + gs0.length) (hb0 : bWire < N + gs0.length)
    (hConst : ∀ x : List Bool, x.length = N →
      (b2Wires gs0 x)[wT]?.getD false = true ∧ (b2Wires gs0 x)[wF]?.getD false = false)
    (k : ℕ) (hk : k ≤ b2CircLen n S) :
    let r := buildSearchBits N wT wF uN uS uM1 uS1 cAgree jBits E cWires bWire k gs0 []
    gs0.length ≤ r.1.length ∧
    r.1.length ≤ gs0.length + k * (S2 + 1) ∧
    gatesValid N r.1 ∧
    r.2.length = k ∧
    (∀ u ∈ r.2, u < N + r.1.length) ∧
    (∀ x : List Bool, x.length = N →
      (∀ u < N + gs0.length, (b2Wires r.1 x)[u]? = (b2Wires gs0 x)[u]?) ∧
      (L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits
          (cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false))
          ((b2Wires gs0 x)[bWire]?.getD false) []) = true →
        L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits
          (cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false))
          ((b2Wires gs0 x)[bWire]?.getD false)
          (r.2.map (fun u => (b2Wires r.1 x)[u]?.getD false))) = true)) := by
  induction k with
  | zero =>
      dsimp only [buildSearchBits]
      refine ⟨le_refl _, by simp, hv0, rfl, by simp, fun x _ => ⟨fun _ _ => rfl, fun h => h⟩⟩
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hGe, hLe, hVal1, hPfLen, hPfB, hEval1⟩
      dsimp only [buildSearchBits]
      set res := buildSearchBits N wT wF uN uS uM1 uS1 cAgree jBits E cWires bWire k gs0 []
      set gs1 := res.1
      set pf1 := res.2
      have hT1 : wT < N + gs1.length := by omega
      have hF1 : wF < N + gs1.length := by omega
      have hc1 : ∀ u ∈ cWires, u < N + gs1.length := fun u hu => lt_of_lt_of_le (hc0 u hu) (by omega)
      have hb1 : bWire < N + gs1.length := by omega
      have hpf1F : ∀ u ∈ pf1 ++ [wF], u < N + gs1.length := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hPfB u h1
        · simp at h2; subst h2; exact hF1
      set qWires := extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires bWire (pf1 ++ [wF])
      have hqLen : qWires.length = extQueryLen n S M1 S1 (b2CircLen n S) (k + 1) := by
        simp [qWires, length_extQueryWires, extQueryLen, huN, huS, huM1, huS1, hcAg, hj, hcLen, hPfLen]
      have hqMem : ∀ v ∈ qWires, v < N + gs1.length :=
        mem_extQueryWires hT1 hF1 _ _ _ _ _ _ hc1 hb1 hpf1F
      have hEValidK : b2Valid qWires.length (E (pf1.length + 1)) := by
        rw [hqLen, hPfLen]; exact hEValid (k + 1) hk
      have hEmbSpec := embedCirc_spec hVal1 hEValidK hqMem
      set emb := embedCirc N gs1 (E (pf1.length + 1)) qWires
      rcases hEmbSpec with ⟨hEmbLen, hEmbVal, hEmbOut, hEmbEval⟩
      set bitWire := N + emb.1.length
      set gs2 := emb.1 ++ [(fun a _ => !a, emb.2, 0)]
      have hVal2 : gatesValid N gs2 :=
        gatesValid_snoc hEmbVal hEmbOut (by omega)
      have hLen2 : gs2.length = gs1.length + (E (pf1.length + 1)).1.length + 1 := by
        simp [gs2, hEmbLen]
      have hESizeK : (E (pf1.length + 1)).1.length ≤ S2 := by
        rw [hPfLen]; exact hESize (k + 1) hk
      refine ⟨by omega, by nlinarith, hVal2, by simp [hPfLen], ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact lt_of_lt_of_le (hPfB u h1) (by omega)
        · simp at h2; subst h2; simp [gs2, bitWire]
      · intro x hx
        have hgs1_prefix : ∀ u < N + gs1.length, (b2Wires gs2 x)[u]? = (b2Wires gs1 x)[u]? := by
          intro u hu
          have h1 : (b2Wires gs2 x)[u]? = (b2Wires emb.1 x)[u]? := by
            rw [show gs2 = emb.1 ++ [(fun a _ => !a, emb.2, 0)] from rfl, b2Wires_append]
            exact b2Wires_getElem?_prefix _ _ (by rw [b2Wires_length, hx]; omega)
          have h2 : (b2Wires emb.1 x)[u]? = (b2Wires gs1 x)[u]? := by
            dsimp only [emb, embedCirc]
            rw [b2Wires_append]
            exact b2Wires_getElem?_prefix _ _ (by rw [b2Wires_length, hx]; exact hu)
          exact h1.trans h2
        rcases hEval1 x hx with ⟨hPres0, hExt1⟩
        refine ⟨fun u hu => (hgs1_prefix u (by omega)).trans (hPres0 u hu), ?_⟩
        intro hEx0
        have hEx1 := hExt1 hEx0
        have hConst0 := hConst x hx
        have hT1v : (b2Wires gs1 x)[wT]?.getD false = true := by
          rw [hPres0 wT hT0]; exact hConst0.1
        have hF1v : (b2Wires gs1 x)[wF]?.getD false = false := by
          rw [hPres0 wF hF0]; exact hConst0.2
        have hcMapEq : cWires.map (fun u => (b2Wires gs1 x)[u]?.getD false) =
            cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false) :=
          List.map_congr_left (fun u hu => by rw [hPres0 u (hc0 u hu)])
        have hbEq : (b2Wires gs1 x)[bWire]?.getD false = (b2Wires gs0 x)[bWire]?.getD false := by
          rw [hPres0 bWire hb0]
        have hpf1MapEq : pf1.map (fun u => (b2Wires gs2 x)[u]?.getD false) =
            pf1.map (fun u => (b2Wires gs1 x)[u]?.getD false) :=
          List.map_congr_left (fun u hu => by rw [hgs1_prefix u (hPfB u hu)])
        have hbitVal : (b2Wires gs2 x)[bitWire]?.getD false =
            !(L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits
              (cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false))
              ((b2Wires gs0 x)[bWire]?.getD false)
              (pf1.map (fun u => (b2Wires gs1 x)[u]?.getD false) ++ [false]))) := by
          dsimp only [gs2, bitWire]
          rw [← hx, b2Wires_snoc_last, hEmbEval x hx]
          have hqMap : qWires.map (fun u => (b2Wires gs1 x)[u]?.getD false) =
              packExt uN uS uM1 uS1 cAgree jBits
                (cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false))
                ((b2Wires gs0 x)[bWire]?.getD false)
                (pf1.map (fun u => (b2Wires gs1 x)[u]?.getD false) ++ [false]) := by
            dsimp only [qWires]
            rw [map_extQueryWires wT wF (b2Wires gs1 x) hT1v hF1v, hcMapEq, hbEq]
            simp [hF1v]
          have hqMapLen : (qWires.map (fun u => (b2Wires gs1 x)[u]?.getD false)).length =
              extQueryLen n S M1 S1 (b2CircLen n S) (k + 1) := by
            rw [List.length_map, hqLen]
          rw [hPfLen, hECorr (k + 1) hk _ hqMapLen, hqMap]
        set cBits := cWires.map (fun u => (b2Wires gs0 x)[u]?.getD false)
        set bBit := (b2Wires gs0 x)[bWire]?.getD false
        set pfBits := pf1.map (fun u => (b2Wires gs1 x)[u]?.getD false)
        have hmapNew : (pf1 ++ [bitWire]).map (fun u => (b2Wires gs2 x)[u]?.getD false) =
            pfBits ++ [!(L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBits bBit (pfBits ++ [false])))] := by
          simp only [List.map_append, List.map_singleton, hpf1MapEq, hbitVal]
        rw [hmapNew]
        cases hTry : L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBits bBit (pfBits ++ [false])) with
        | true => simpa using hTry
        | false =>
            simp only [Bool.not_false]
            have hEx1' := (L_ext_circ_packExt_iff uN uS uM1 uS1 cAgree jBits cBits bBit pfBits
              (by rw [hj, huN])).mp hEx1
            rcases hEx1' with ⟨w, hwl, hpf, hag, hev⟩
            have hpfLen' : pfBits.length = k := by simp [pfBits, hPfLen]
            have hltw : pfBits.length < w.length := by rw [hpfLen', hwl, huN, huS]; omega
            rcases hpf with ⟨rest, hrest⟩
            cases rest with
            | nil => simp [← hrest] at hltw
            | cons d rest =>
                cases d with
                | false =>
                    exfalso
                    have hFalseEx : L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBits bBit
                        (pfBits ++ [false])) = true :=
                      (L_ext_circ_packExt_iff _ _ _ _ _ _ _ _ _ (by rw [hj, huN])).mpr
                        ⟨w, hwl, ⟨rest, by simpa [List.append_assoc] using hrest⟩, hag, hev⟩
                    rw [hTry] at hFalseEx
                    exact Bool.false_ne_true hFalseEx
                | true =>
                    exact (L_ext_circ_packExt_iff _ _ _ _ _ _ _ _ _ (by rw [hj, huN])).mpr
                      ⟨w, hwl, ⟨rest, by simpa [List.append_assoc] using hrest⟩, hag, hev⟩

/-- One streaming step at truth-table index `j < 2^n`. -/
def buildStep (N wT wF : ℕ) (uN uS uM1 uS1 cAgree : List Bool) (n Lc : ℕ)
    (E : ℕ → B2Circuit) (j : ℕ) (gs : List B2Gate) (okWire : ℕ) (cWires : List ℕ) :
    List B2Gate × ℕ × List ℕ :=
  let jBits := natToBitsBE n j
  let q0 := extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWires j []
  let emb0 := embedCirc N gs (E 0) q0
  let okNew := N + emb0.1.length
  let gs1 := emb0.1 ++ [(fun a b => a && b, okWire, emb0.2)]
  let sr := buildSearchBits N wT wF uN uS uM1 uS1 cAgree jBits E cWires j Lc gs1 []
  (sr.1, okNew, sr.2)

/-- Chain `steps` streaming steps `j = 0, 1, ..., steps - 1`. -/
def buildStream (N wT wF : ℕ) (uN uS uM1 uS1 cAgree : List Bool) (n Lc : ℕ)
    (E : ℕ → B2Circuit) :
    ℕ → List B2Gate → ℕ → List ℕ → List B2Gate × ℕ × List ℕ
  | 0, gs, okWire, cWires => (gs, okWire, cWires)
  | m + 1, gs, okWire, cWires =>
      let prev := buildStream N wT wF uN uS uM1 uS1 cAgree n Lc E m gs okWire cWires
      buildStep N wT wF uN uS uM1 uS1 cAgree n Lc E m prev.1 prev.2.1 prev.2.2

/-- Streaming invariant after processing indices `0, ..., m - 1` of `table`. -/
def StreamInv (uN uS : List Bool) (Lc m : ℕ) (table : List Bool)
    (okVal : Bool) (cBits : List Bool) : Prop :=
  (okVal = true →
    cBits.length = Lc ∧
    ∀ i < m, evalB2Circ ((uN, uS), (cBits, natToBitsBE uN.length i)) = table[i]?.getD false) ∧
  (okVal = false →
    ¬ ∃ w : List Bool, w.length = Lc ∧
      ∀ i < m, evalB2Circ ((uN, uS), (w, natToBitsBE uN.length i)) = table[i]?.getD false)

private lemma buildStream_spec
    {n S M1 S1 S2 : ℕ} (_hn : 0 < n)
    {uN uS uM1 uS1 cAgree : List Bool}
    (huN : uN.length = n) (huS : uS.length = S)
    (huM1 : uM1.length = M1) (huS1 : uS1.length = S1)
    (hcAg : cAgree.length = b2CircLen M1 S1)
    (hAgreeSpec : ∀ (jBits c w : List Bool),
      jBits.length = n → c.length = b2CircLen n S → w.length = b2CircLen n S →
      (evalB2Circ ((uM1, uS1), (cAgree, pack5 ((uN, uS), (jBits, (c, w))))) = true ↔
        ∀ i < valBE jBits,
          evalB2Circ ((uN, uS), (c, natToBitsBE n i)) =
            evalB2Circ ((uN, uS), (w, natToBitsBE n i))))
    {E : ℕ → B2Circuit}
    (hEValid : ∀ k ≤ b2CircLen n S, b2Valid (extQueryLen n S M1 S1 (b2CircLen n S) k) (E k))
    (hESize : ∀ k ≤ b2CircLen n S, (E k).1.length ≤ S2)
    (hECorr : ∀ k ≤ b2CircLen n S, ∀ z : List Bool,
      z.length = extQueryLen n S M1 S1 (b2CircLen n S) k → b2Run (E k) z = L_ext_circ z)
    (m : ℕ) (hm : m ≤ 2 ^ n) :
    let N := 2 ^ n
    let Lc := b2CircLen n S
    let gs0 : List B2Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
    let wF := N
    let wT := N + 1
    let r := buildStream N wT wF uN uS uM1 uS1 cAgree n Lc E m gs0 wT (List.replicate Lc wF)
    r.1.length ≤ 2 + m * ((Lc + 1) * (S2 + 1)) ∧
    gatesValid N r.1 ∧
    wT < N + r.1.length ∧ wF < N + r.1.length ∧
    r.2.1 < N + r.1.length ∧
    r.2.2.length = Lc ∧
    (∀ u ∈ r.2.2, u < N + r.1.length) ∧
    (∀ table : List Bool, table.length = N →
      (b2Wires r.1 table)[wT]?.getD false = true ∧
      (b2Wires r.1 table)[wF]?.getD false = false ∧
      StreamInv uN uS Lc m table
        ((b2Wires r.1 table)[r.2.1]?.getD false)
        (r.2.2.map (fun u => (b2Wires r.1 table)[u]?.getD false))) := by
  set N := 2 ^ n
  set Lc := b2CircLen n S
  set gs0 : List B2Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  set wF := N
  set wT := N + 1
  have hNpos : 0 < N := Nat.two_pow_pos n
  induction m with
  | zero =>
      dsimp only [buildStream]
      have hv0 : gatesValid N gs0 := by
        intro i hi
        simp only [gs0, List.length_cons, List.length_nil] at hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simp [gs0]; omega
        · simp [gs0]
      refine ⟨by simp [gs0], hv0, by simp [gs0], by simp [wF, gs0],
        by simp [gs0], by simp,
        by intro u hu; simp at hu; rcases hu with ⟨_, rfl⟩; simp [wF, gs0], ?_⟩
      intro table htab
      have h0F : (b2Wires gs0 table)[wF]?.getD false = false := by
        have h1 : b2Wires gs0 table = table ++ [false, true] := by
          simp [b2Wires, gs0, List.append_assoc]
        rw [h1, show wF = table.length from htab.symm, List.getElem?_append_right (le_refl _)]
        simp
      have h0T : (b2Wires gs0 table)[wT]?.getD false = true := by
        have h1 : b2Wires gs0 table = table ++ [false, true] := by
          simp [b2Wires, gs0, List.append_assoc]
        rw [h1, show wT = table.length + 1 by omega,
          List.getElem?_append_right (by omega)]
        simp
      refine ⟨h0T, h0F, ?_, ?_⟩
      · intro _; refine ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · intro hfalse; rw [h0T] at hfalse; exact absurd hfalse (by decide)
  | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with
        ⟨hLenP, hValP, hTP, hFP, hOkP, hcLenP, hcBP, hEvalP⟩
      dsimp only [buildStream, buildStep]
      set prev := buildStream N wT wF uN uS uM1 uS1 cAgree n Lc E m gs0 wT (List.replicate Lc wF)
      set gsP := prev.1
      set okP := prev.2.1
      set cWP := prev.2.2
      set jBits := natToBitsBE n m
      have hjLen : jBits.length = n := length_natToBitsBE n m
      have hmLt : m < N := hm
      set q0 := extQueryWires wT wF uN uS uM1 uS1 cAgree jBits cWP m []
      have hq0Len : q0.length = extQueryLen n S M1 S1 Lc 0 := by
        simp [q0, length_extQueryWires, extQueryLen, huN, huS, huM1, huS1, hcAg, hjLen, hcLenP, Lc]
      have hq0Mem : ∀ v ∈ q0, v < N + gsP.length :=
        mem_extQueryWires hTP hFP _ _ _ _ _ _ hcBP (by omega) (by simp)
      have hEmb0 := embedCirc_spec hValP (by rw [hq0Len]; exact hEValid 0 (Nat.zero_le _)) hq0Mem
      set emb0 := embedCirc N gsP (E 0) q0
      rcases hEmb0 with ⟨hEmb0Len, hEmb0Val, hEmb0Out, hEmb0Eval⟩
      set okNew := N + emb0.1.length
      set gs1 := emb0.1 ++ [(fun a b => a && b, okP, emb0.2)]
      have hVal1 : gatesValid N gs1 :=
        gatesValid_snoc hEmb0Val (lt_of_lt_of_le hOkP (by omega)) hEmb0Out
      have hgs1Len : gs1.length = gsP.length + (E 0).1.length + 1 := by
        simp [gs1, hEmb0Len]
      have hgs1_prefix : ∀ table : List Bool, table.length = N →
          ∀ u < N + gsP.length, (b2Wires gs1 table)[u]? = (b2Wires gsP table)[u]? := by
        intro table htab u hu
        have h1 : (b2Wires gs1 table)[u]? = (b2Wires emb0.1 table)[u]? := by
          rw [show gs1 = emb0.1 ++ [(fun a b => a && b, okP, emb0.2)] from rfl, b2Wires_append]
          exact b2Wires_getElem?_prefix _ _ (by rw [b2Wires_length, htab]; omega)
        have h2 : (b2Wires emb0.1 table)[u]? = (b2Wires gsP table)[u]? := by
          dsimp only [emb0, embedCirc]
          rw [b2Wires_append]
          exact b2Wires_getElem?_prefix _ _ (by rw [b2Wires_length, htab]; exact hu)
        exact h1.trans h2
      have hConst1 : ∀ table : List Bool, table.length = N →
          (b2Wires gs1 table)[wT]?.getD false = true ∧
          (b2Wires gs1 table)[wF]?.getD false = false := by
        intro table htab
        rcases hEvalP table htab with ⟨hTv, hFv, _⟩
        exact ⟨by rw [hgs1_prefix table htab wT hTP]; exact hTv,
          by rw [hgs1_prefix table htab wF hFP]; exact hFv⟩
      have hSearch := buildSearchBits_spec (wT := wT) (wF := wF) (bWire := m) hNpos huN huS huM1 huS1 hcAg hjLen
        hEValid hESize hECorr hcLenP gs1 hVal1
        (by omega) (by omega)
        (fun u hu => lt_of_lt_of_le (hcBP u hu) (by omega))
        (by omega) hConst1 Lc (le_refl Lc)
      set sr := buildSearchBits N wT wF uN uS uM1 uS1 cAgree jBits E cWP m Lc gs1 []
      rcases hSearch with ⟨hSrGe, hSrLe, hSrVal, hSrLen, hSrB, hSrEval⟩
      have hE0Sz : (E 0).1.length ≤ S2 := hESize 0 (Nat.zero_le _)
      refine ⟨?_, hSrVal, by omega, by omega, by omega, hSrLen, hSrB, ?_⟩
      · have hstep : gs1.length + Lc * (S2 + 1) ≤ gsP.length + (Lc + 1) * (S2 + 1) := by
          rw [hgs1Len]; nlinarith
        calc sr.1.length ≤ gs1.length + Lc * (S2 + 1) := hSrLe
          _ ≤ gsP.length + (Lc + 1) * (S2 + 1) := hstep
          _ ≤ 2 + m * ((Lc + 1) * (S2 + 1)) + (Lc + 1) * (S2 + 1) := by omega
          _ = 2 + (m + 1) * ((Lc + 1) * (S2 + 1)) := by ring
      · intro table htab
        rcases hEvalP table htab with ⟨hTvP, hFvP, hInvP⟩
        rcases hSrEval table htab with ⟨hSrPres, hSrExt⟩
        have hTvFinal : (b2Wires sr.1 table)[wT]?.getD false = true := by
          rw [hSrPres wT (by omega), hgs1_prefix table htab wT hTP]; exact hTvP
        have hFvFinal : (b2Wires sr.1 table)[wF]?.getD false = false := by
          rw [hSrPres wF (by omega), hgs1_prefix table htab wF hFP]; exact hFvP
        refine ⟨hTvFinal, hFvFinal, ?_⟩
        set cBitsP := cWP.map (fun u => (b2Wires gsP table)[u]?.getD false)
        have hcBitsPLen : cBitsP.length = Lc := by simp [cBitsP, hcLenP]
        have htabM : (b2Wires gsP table)[m]?.getD false = table[m]?.getD false := by
          rw [b2Wires_getElem?_prefix gsP table (by rw [htab]; exact hmLt)]
        have hEx0Val : (b2Wires emb0.1 table)[emb0.2]?.getD false =
            L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBitsP (table[m]?.getD false) []) := by
          rw [hEmb0Eval table htab]
          have hq0Map : q0.map (fun u => (b2Wires gsP table)[u]?.getD false) =
              packExt uN uS uM1 uS1 cAgree jBits cBitsP (table[m]?.getD false) [] := by
            dsimp only [q0]
            rw [map_extQueryWires wT wF (b2Wires gsP table) hTvP hFvP, htabM]
            rfl
          have hq0MapLen : (q0.map (fun u => (b2Wires gsP table)[u]?.getD false)).length =
              extQueryLen n S M1 S1 Lc 0 := by
            rw [List.length_map, hq0Len]
          rw [hECorr 0 (Nat.zero_le _) _ hq0MapLen, hq0Map]
        have hOkNewVal : (b2Wires sr.1 table)[okNew]?.getD false =
            ((b2Wires gsP table)[okP]?.getD false &&
              L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBitsP (table[m]?.getD false) [])) := by
          rw [hSrPres okNew (by simp [okNew, gs1])]
          dsimp only [gs1, okNew]
          have htabN : table.length = N := htab
          rw [← htabN, b2Wires_snoc_last, hEx0Val]
          have hOkP_emb : (b2Wires emb0.1 table)[okP]? = (b2Wires gsP table)[okP]? := by
            dsimp only [emb0, embedCirc]
            rw [b2Wires_append]
            exact b2Wires_getElem?_prefix _ _ (by rw [b2Wires_length, htab]; exact hOkP)
          rw [hOkP_emb]
        have hcBits1Eq : cWP.map (fun u => (b2Wires gs1 table)[u]?.getD false) = cBitsP :=
          List.map_congr_left (fun u hu => by rw [hgs1_prefix table htab u (hcBP u hu)])
        have htabM1 : (b2Wires gs1 table)[m]?.getD false = table[m]?.getD false := by
          rw [hgs1_prefix table htab m (by omega), htabM]
        rw [hcBits1Eq, htabM1] at hSrExt
        constructor
        · intro hTrue
          rw [hOkNewVal, Bool.and_eq_true] at hTrue
          rcases hTrue with ⟨hOkPTrue, hEx0True⟩
          rcases hInvP.1 hOkPTrue with ⟨_, hAgreePrev⟩
          have hFinalEx := hSrExt hEx0True
          have hFinalSpec := (L_ext_circ_packExt_iff uN uS uM1 uS1 cAgree jBits cBitsP
            (table[m]?.getD false) (sr.2.map (fun u => (b2Wires sr.1 table)[u]?.getD false))
            (by rw [hjLen, huN])).mp hFinalEx
          rcases hFinalSpec with ⟨w, hwl, hpf, hag, hev⟩
          have hsrMapLen : (sr.2.map (fun u => (b2Wires sr.1 table)[u]?.getD false)).length = Lc := by
            simp [hSrLen]
          have hwEq : sr.2.map (fun u => (b2Wires sr.1 table)[u]?.getD false) = w := by
            rcases hpf with ⟨rest, hrest⟩
            have hrestNil : rest = [] := by
              have hlenSum : (sr.2.map (fun u => (b2Wires sr.1 table)[u]?.getD false)).length + rest.length = w.length := by
                rw [← List.length_append, hrest]
              rw [hsrMapLen, hwl, huN, huS] at hlenSum
              have : rest.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero this
            simpa [hrestNil] using hrest
          rw [hwEq]
          refine ⟨by rw [hwl, huN, huS], fun i hi => ?_⟩
          by_cases him : i < m
          · have hag' := (hAgreeSpec jBits cBitsP w hjLen hcBitsPLen (by rw [hwl, huN, huS])).mp hag
            have hvalJ : valBE jBits = m := valBE_natToBitsBE hmLt
            rw [huN, ← hag' i (by rw [hvalJ]; exact him), ← huN]
            exact hAgreePrev i him
          · have hiEq : i = m := by omega
            subst hiEq
            rw [huN]
            exact hev
        · intro hFalse
          rw [hOkNewVal, Bool.and_eq_false_iff] at hFalse
          rintro ⟨w, hwl, hwAgree⟩
          rcases hFalse with hOkPFalse | hEx0False
          · exact hInvP.2 hOkPFalse ⟨w, hwl, fun i hi => hwAgree i (Nat.lt_succ_of_lt hi)⟩
          · have hOkPTrue : (b2Wires gsP table)[okP]?.getD false = true := by
              cases h : (b2Wires gsP table)[okP]?.getD false
              · exact absurd ⟨w, hwl, fun i hi => hwAgree i (Nat.lt_succ_of_lt hi)⟩ (hInvP.2 h)
              · rfl
            rcases hInvP.1 hOkPTrue with ⟨_, hAgreePrev⟩
            have hEx0True : L_ext_circ (packExt uN uS uM1 uS1 cAgree jBits cBitsP
                (table[m]?.getD false) []) = true := by
              refine (L_ext_circ_packExt_iff uN uS uM1 uS1 cAgree jBits cBitsP
                (table[m]?.getD false) [] (by rw [hjLen, huN])).mpr ?_
              refine ⟨w, by rw [hwl, huN, huS], List.nil_prefix, ?_, ?_⟩
              · refine (hAgreeSpec jBits cBitsP w hjLen hcBitsPLen hwl).mpr ?_
                intro i hi
                have hvalJ : valBE jBits = m := valBE_natToBitsBE hmLt
                rw [hvalJ] at hi
                rw [← huN, hAgreePrev i hi, hwAgree i (Nat.lt_succ_of_lt hi)]
              · simpa [jBits, huN] using hwAgree m (Nat.lt_succ_self m)
            rw [hEx0False] at hEx0True
            exact Bool.false_ne_true hEx0True

end StreamingCircuit

/- ## Section 8: Elementary Asymptotic Size Bounds & Main Theorem `R3.H2` -/

section MainTheorem

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases h4 : 4 ≤ m
      · have hih := ih h4
        have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
        calc (m + 1) * (m + 1) ≤ 2 * (m * m) := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (m + 1) := by ring
      · have hmEq : m = 3 := by omega
        subst hmEq
        decide

private lemma b2CircLen_le_four_mul_sq {n S : ℕ} (hB : 4 ≤ n + S) :
    b2CircLen n S ≤ 4 * (n + S) ^ 2 := by
  unfold b2CircLen
  have h1 : n + S - 1 ≤ n + S := Nat.sub_le _ _
  nlinarith

private lemma pack5_len_bound (uN uS jBits c c' : List Bool) :
    (pack5 ((uN, uS), (jBits, (c, c')))).length =
      2 * uN.length + 2 * uS.length + 2 * jBits.length + 2 * c.length + c'.length + 4 := by
  simp only [pack5, List.length_append, length_delimit]
  ring

theorem r3_h2_main : OMA.R_ComplexityTheory_P_ne_NP_R3.H2 := by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R3.H2]
  intro hNP
  obtain ⟨A₁, d₁, hDis⟩ := hNP L_disagree L_disagree_mem_NP
  obtain ⟨A₂, d₂, hExt⟩ := hNP L_ext_circ L_ext_circ_mem_NP
  -- Uniform polynomial-degree and constant bounds in `B = n + 2^m` (for `B ≥ 4`).
  let e1 : ℕ := 2 * d₁
  let K1 : ℕ := (A₁ + 1) * 17 ^ d₁
  let K1' : ℕ := K1 + 16
  let eM : ℕ := 2 * e1 + 4
  let CM : ℕ := 24 + 2 * K1' + 8 * K1' ^ 2
  let D : ℕ := 2 + d₂ * eM
  let Kstep : ℕ := 5 * (A₂ * (CM + 1) ^ d₂ + 1) + 2
  refine ⟨max 2 (10 * D + 1), le_max_left _ _, fun q hq => ?_⟩
  let m₀ : ℕ := max (max 4 q) ((Kstep * 2 ^ D) ^ 10)
  refine ⟨m₀, le_trans (by decide : 1 ≤ 4) (le_trans (le_max_left 4 q) (le_max_left _ _)),
    fun m hm => ?_⟩
  set n := q * m
  set S := 2 ^ m
  set B := n + S
  have hm4 : 4 ≤ m := le_trans (le_max_left 4 q) (le_trans (le_max_left _ _) hm)
  have hqm : q ≤ m := le_trans (le_max_right 4 q) (le_trans (le_max_left _ _) hm)
  have hq2 : 2 ≤ q := le_trans (le_max_left 2 _) hq
  have hnPos : 0 < n := Nat.mul_pos (by omega) (by omega)
  have hB4 : 4 ≤ B := by
    have hn2 : 2 ≤ n := by
      have : 2 * 4 ≤ q * m := Nat.mul_le_mul hq2 hm4
      dsimp only [n]; omega
    have hS2 : 2 ≤ S := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega
  have hBpos : 1 ≤ B := by omega
  set Lc := b2CircLen n S
  have hLcB : Lc ≤ 4 * B ^ 2 := b2CircLen_le_four_mul_sq hB4
  -- Step 1: Instantiate `C_dis` on length `M₁` and negate it to get `C_agree`.
  set M1 := 4 * n + 2 * S + 3 * Lc + 4
  have hM1Pos : 0 < M1 := by omega
  obtain ⟨Cdis, hCdisV, hCdisSz, hCdisCorr⟩ := hDis M1 hM1Pos
  let Cagree : B2Circuit := (Cdis.1 ++ [(fun a _ => !a, Cdis.2, 0)], M1 + Cdis.1.length)
  have hCagV : b2Valid M1 Cagree := by
    refine ⟨by simp [Cagree], ?_⟩
    exact gatesValid_snoc hCdisV.2 hCdisV.1 (by omega)
  set S1 := Cagree.1.length
  have hS1Eq : S1 = Cdis.1.length + 1 := by simp [S1, Cagree]
  have hCagCorr : ∀ z : List Bool, z.length = M1 → b2Run Cagree z = !(L_disagree z) := by
    intro z hz
    dsimp only [b2Run, Cagree]
    rw [← hz, b2Wires_snoc_last]
    have hrun : (b2Wires Cdis.1 z)[Cdis.2]?.getD false = L_disagree z := hCdisCorr z hz
    rw [hrun]
  let uN := List.replicate n true
  let uS := List.replicate S true
  let uM1 := List.replicate M1 true
  let uS1 := List.replicate S1 true
  let cAgree := encodeB2Circ M1 S1 Cagree
  have huN : uN.length = n := List.length_replicate
  have huS : uS.length = S := List.length_replicate
  have huM1 : uM1.length = M1 := List.length_replicate
  have huS1 : uS1.length = S1 := List.length_replicate
  have hcAgLen : cAgree.length = b2CircLen M1 S1 := length_encodeB2Circ hCagV (le_refl S1)
  have hAgreeSpec : ∀ (jBits c w : List Bool),
      jBits.length = n → c.length = Lc → w.length = Lc →
      (evalB2Circ ((uM1, uS1), (cAgree, pack5 ((uN, uS), (jBits, (c, w))))) = true ↔
        ∀ i < valBE jBits,
          evalB2Circ ((uN, uS), (c, natToBitsBE n i)) =
            evalB2Circ ((uN, uS), (w, natToBitsBE n i))) := by
    intro jBits c w hj hc hw
    have hp5Len : (pack5 ((uN, uS), (jBits, (c, w)))).length = M1 := by
      rw [pack5_len_bound, huN, huS, hj, hc, hw]; omega
    rw [evalB2Circ_encodeB2Circ hCagV (le_refl S1) huM1 huS1 hp5Len, hCagCorr _ hp5Len,
      Bool.not_eq_true']
    simpa [huN] using L_disagree_pack5_false_iff uN uS jBits c w (by rw [hj, huN])
  -- Step 2: Bound `M1`, `S1`, `b2CircLen M1 S1`, and `extQueryLen n S M1 S1 Lc k`.
  have hM1B : M1 ≤ 16 * B ^ 2 := by
    have h4B : 4 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right B hB4
    have h4le : 4 ≤ B ^ 2 := le_trans (by omega : 4 ≤ 4 * B) h4B
    have h4n2S : 4 * n + 2 * S ≤ 4 * B := by dsimp only [B]; omega
    have hM1_le : M1 ≤ 4 * B + 3 * (4 * B ^ 2) + 4 := by dsimp only [M1]; omega
    omega
  have hS1B : S1 ≤ K1 * B ^ e1 := by
    have hB2pos : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hM1p1 : M1 + 1 ≤ 17 * B ^ 2 := by omega
    have hpow : (M1 + 1) ^ d₁ ≤ 17 ^ d₁ * B ^ e1 := by
      calc (M1 + 1) ^ d₁ ≤ (17 * B ^ 2) ^ d₁ := Nat.pow_le_pow_left hM1p1 d₁
        _ = 17 ^ d₁ * (B ^ 2) ^ d₁ := Nat.mul_pow 17 (B ^ 2) d₁
        _ = 17 ^ d₁ * B ^ e1 := by rw [← Nat.pow_mul]
    have h1le : 1 ≤ 17 ^ d₁ * B ^ e1 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    calc S1 = Cdis.1.length + 1 := hS1Eq
      _ ≤ A₁ * (M1 + 1) ^ d₁ + 1 := Nat.add_le_add_right hCdisSz 1
      _ ≤ A₁ * (17 ^ d₁ * B ^ e1) + 1 * (17 ^ d₁ * B ^ e1) :=
          Nat.add_le_add (Nat.mul_le_mul_left A₁ hpow) (by omega)
      _ = K1 * B ^ e1 := by dsimp only [K1]; ring
  have hM1S1B : M1 + S1 ≤ K1' * B ^ (e1 + 2) := by
    have hBe1 : 1 ≤ B ^ e1 := Nat.one_le_pow _ _ (by omega)
    have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hM1' : M1 ≤ 16 * B ^ (e1 + 2) := by
      calc M1 ≤ 16 * B ^ 2 := hM1B
        _ = 16 * (1 * B ^ 2) := by ring
        _ ≤ 16 * (B ^ e1 * B ^ 2) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hBe1)
        _ = 16 * B ^ (e1 + 2) := by rw [← Nat.pow_add]
    have hS1' : S1 ≤ K1 * B ^ (e1 + 2) := by
      calc S1 ≤ K1 * B ^ e1 := hS1B
        _ = K1 * (B ^ e1 * 1) := by ring
        _ ≤ K1 * (B ^ e1 * B ^ 2) := Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left _ hB2)
        _ = K1 * B ^ (e1 + 2) := by rw [← Nat.pow_add]
    calc M1 + S1 ≤ 16 * B ^ (e1 + 2) + K1 * B ^ (e1 + 2) := Nat.add_le_add hM1' hS1'
      _ = K1' * B ^ (e1 + 2) := by dsimp only [K1']; ring
  have hAgLenB : b2CircLen M1 S1 ≤ 4 * K1' ^ 2 * B ^ eM := by
    have hMS4 : 4 ≤ M1 + S1 := by omega
    calc b2CircLen M1 S1 ≤ 4 * (M1 + S1) ^ 2 := b2CircLen_le_four_mul_sq hMS4
      _ ≤ 4 * (K1' * B ^ (e1 + 2)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hM1S1B 2)
      _ = 4 * K1' ^ 2 * B ^ eM := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
          have : (e1 + 2) * 2 = eM := by dsimp only [eM]; omega
          rw [this]; ring
  have hBeM_ge_B2 : B ^ 2 ≤ B ^ eM := Nat.pow_le_pow_right hBpos (by dsimp only [eM]; omega)
  have hBeM_ge_Be12 : B ^ (e1 + 2) ≤ B ^ eM := Nat.pow_le_pow_right hBpos (by dsimp only [eM]; omega)
  have hBeM_ge_B : B ≤ B ^ eM :=
    le_trans (by rw [sq]; exact Nat.le_mul_of_pos_left B (by omega)) hBeM_ge_B2
  have hBeM_ge_1 : 1 ≤ B ^ eM := Nat.one_le_pow _ _ (by omega)
  have hExtQLenB : ∀ k ≤ Lc, extQueryLen n S M1 S1 Lc k ≤ CM * B ^ eM := by
    intro k hk
    have hsum : extQueryLen n S M1 S1 Lc k ≤
        4 * B + 2 * (M1 + S1) + 2 * b2CircLen M1 S1 + 3 * Lc + 8 := by
      dsimp only [extQueryLen, B]; omega
    have h1 : 4 * B ≤ 4 * B ^ eM := Nat.mul_le_mul_left 4 hBeM_ge_B
    have h2 : 2 * (M1 + S1) ≤ 2 * K1' * B ^ eM := by
      calc 2 * (M1 + S1) ≤ 2 * (K1' * B ^ (e1 + 2)) := Nat.mul_le_mul_left 2 hM1S1B
        _ = 2 * K1' * B ^ (e1 + 2) := by ring
        _ ≤ 2 * K1' * B ^ eM := Nat.mul_le_mul_left _ hBeM_ge_Be12
    have h3 : 2 * b2CircLen M1 S1 ≤ 8 * K1' ^ 2 * B ^ eM := by
      calc 2 * b2CircLen M1 S1 ≤ 2 * (4 * K1' ^ 2 * B ^ eM) := Nat.mul_le_mul_left 2 hAgLenB
        _ = 8 * K1' ^ 2 * B ^ eM := by ring
    have h4 : 3 * Lc ≤ 12 * B ^ eM := by
      calc 3 * Lc ≤ 3 * (4 * B ^ 2) := Nat.mul_le_mul_left 3 hLcB
        _ = 12 * B ^ 2 := by ring
        _ ≤ 12 * B ^ eM := Nat.mul_le_mul_left 12 hBeM_ge_B2
    have h5 : 8 ≤ 8 * B ^ eM := by simpa using Nat.mul_le_mul_left 8 hBeM_ge_1
    calc extQueryLen n S M1 S1 Lc k
        ≤ 4 * B + 2 * (M1 + S1) + 2 * b2CircLen M1 S1 + 3 * Lc + 8 := hsum
      _ ≤ 4 * B ^ eM + 2 * K1' * B ^ eM + 8 * K1' ^ 2 * B ^ eM + 12 * B ^ eM + 8 * B ^ eM := by omega
      _ = CM * B ^ eM := by dsimp only [CM]; ring
  -- Step 3: Instantiate `E k` for each `k ≤ Lc` from `hExt`.
  have hEEx : ∀ k : ℕ, ∃ c : B2Circuit,
      b2Valid (extQueryLen n S M1 S1 Lc k) c ∧
      c.1.length ≤ A₂ * (extQueryLen n S M1 S1 Lc k + 1) ^ d₂ ∧
      ∀ z : List Bool, z.length = extQueryLen n S M1 S1 Lc k → b2Run c z = L_ext_circ z := by
    intro k
    exact hExt (extQueryLen n S M1 S1 Lc k) (by dsimp only [extQueryLen]; omega)
  choose E hEV hESz hECorr using hEEx
  set S2 := A₂ * ((CM + 1) * B ^ eM) ^ d₂
  have hESize : ∀ k ≤ Lc, (E k).1.length ≤ S2 := by
    intro k hk
    have hq := hExtQLenB k hk
    have hqp1 : extQueryLen n S M1 S1 Lc k + 1 ≤ (CM + 1) * B ^ eM := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hq hBeM_ge_1
    exact le_trans (hESz k) (Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left hqp1 d₂))
  -- Step 4: Build the `2^n`-step streaming circuit and verify validity, correctness, and size.
  set N := 2 ^ n
  let gs0 : List B2Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  let r := buildStream N (N + 1) N uN uS uM1 uS1 cAgree n Lc E N gs0 (N + 1) (List.replicate Lc N)
  have hSpec := buildStream_spec hnPos huN huS huM1 huS1 hcAgLen hAgreeSpec
    (fun k _ => hEV k) hESize (fun k _ => hECorr k) N (le_refl N)
  rcases hSpec with ⟨hRLen, hRVal, _, _, hROk, _, _, hREval⟩
  let Cfinal : B2Circuit := (r.1, r.2.1)
  refine ⟨Cfinal, ⟨hROk, hRVal⟩, ?_, ?_⟩
  · -- Size bound: `Cfinal.1.length ^ 10 ≤ 2 ^ (11 * n)`
    have hS2Bound : S2 + 1 ≤ (A₂ * (CM + 1) ^ d₂ + 1) * B ^ (d₂ * eM) := by
      have h1le : 1 ≤ B ^ (d₂ * eM) := Nat.one_le_pow _ _ (by omega)
      have hS2eq : S2 = A₂ * (CM + 1) ^ d₂ * B ^ (d₂ * eM) := by
        dsimp only [S2]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm eM d₂]; ring
      rw [hS2eq, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1le _
    have hLcp1 : Lc + 1 ≤ 5 * B ^ 2 := by
      have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hStepB : (Lc + 1) * (S2 + 1) ≤ (5 * (A₂ * (CM + 1) ^ d₂ + 1)) * B ^ D := by
      calc (Lc + 1) * (S2 + 1)
          ≤ (5 * B ^ 2) * ((A₂ * (CM + 1) ^ d₂ + 1) * B ^ (d₂ * eM)) :=
            Nat.mul_le_mul hLcp1 hS2Bound
        _ = (5 * (A₂ * (CM + 1) ^ d₂ + 1)) * (B ^ 2 * B ^ (d₂ * eM)) := by ring
        _ = (5 * (A₂ * (CM + 1) ^ d₂ + 1)) * B ^ D := by rw [← Nat.pow_add]
    have hBD_pos : 1 ≤ B ^ D := Nat.one_le_pow _ _ (by omega)
    have hN_pos : 1 ≤ N := Nat.one_le_two_pow
    have h2le : 2 ≤ 2 * (N * B ^ D) := by
      simpa using Nat.mul_le_mul_left 2 (Nat.mul_le_mul hN_pos hBD_pos)
    have hTotalB : Cfinal.1.length ≤ Kstep * (N * B ^ D) := by
      calc Cfinal.1.length ≤ 2 + N * ((Lc + 1) * (S2 + 1)) := hRLen
        _ ≤ 2 * (N * B ^ D) + N * ((5 * (A₂ * (CM + 1) ^ d₂ + 1)) * B ^ D) :=
            Nat.add_le_add h2le (Nat.mul_le_mul_left N hStepB)
        _ = Kstep * (N * B ^ D) := by dsimp only [Kstep]; ring
    have hB_le : B ≤ 2 ^ (m + 1) := by
      have hqm_le : q * m ≤ 2 ^ m := le_trans (Nat.mul_le_mul_right m hqm) (sq_le_two_pow hm4)
      dsimp only [B, n, S]
      rw [pow_succ']
      omega
    have hBD_le : B ^ D ≤ 2 ^ D * 2 ^ (D * m) := by
      calc B ^ D ≤ (2 ^ (m + 1)) ^ D := Nat.pow_le_pow_left hB_le D
        _ = 2 ^ ((m + 1) * D) := (Nat.pow_mul 2 (m + 1) D).symm
        _ = 2 ^ (D + D * m) := by congr 1; ring
        _ = 2 ^ D * 2 ^ (D * m) := Nat.pow_add 2 D (D * m)
    have hC_le : Cfinal.1.length ≤ (Kstep * 2 ^ D) * 2 ^ (n + D * m) := by
      calc Cfinal.1.length ≤ Kstep * (2 ^ n * B ^ D) := hTotalB
        _ ≤ Kstep * (2 ^ n * (2 ^ D * 2 ^ (D * m))) :=
            Nat.mul_le_mul_left Kstep (Nat.mul_le_mul_left (2 ^ n) hBD_le)
        _ = (Kstep * 2 ^ D) * (2 ^ n * 2 ^ (D * m)) := by ring
        _ = (Kstep * 2 ^ D) * 2 ^ (n + D * m) := by rw [← Nat.pow_add]
    have hKpow : (Kstep * 2 ^ D) ^ 10 ≤ 2 ^ m := by
      have hle_m : (Kstep * 2 ^ D) ^ 10 ≤ m := le_trans (le_max_right _ _) hm
      exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hle_m)
    have hExp : 10 * (n + D * m) + m ≤ 11 * n := by
      have hqD : 10 * D + 1 ≤ q := le_trans (le_max_right 2 _) hq
      have h1 : (10 * D + 1) * m ≤ q * m := Nat.mul_le_mul_right m hqD
      have h2 : (10 * D + 1) * m = 10 * (D * m) + m := by ring
      dsimp only [n]; omega
    calc Cfinal.1.length ^ 10
        ≤ ((Kstep * 2 ^ D) * 2 ^ (n + D * m)) ^ 10 := Nat.pow_le_pow_left hC_le 10
      _ = (Kstep * 2 ^ D) ^ 10 * (2 ^ (n + D * m)) ^ 10 := Nat.mul_pow _ _ 10
      _ = (Kstep * 2 ^ D) ^ 10 * 2 ^ (10 * (n + D * m)) := by
          rw [← Nat.pow_mul, Nat.mul_comm (n + D * m) 10]
      _ ≤ 2 ^ m * 2 ^ (10 * (n + D * m)) := Nat.mul_le_mul_right _ hKpow
      _ = 2 ^ (10 * (n + D * m) + m) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right (by decide) hExp
  · -- Correctness: `small n (2^m / (10*n)) table → run = true` and `¬ small n (2^m) table → run = false`.
    intro table htab
    rcases hREval table htab with ⟨_, _, hInv⟩
    constructor
    · intro hSmallLow
      rcases hSmallLow with ⟨c, hcV, hcSz, hcRun⟩
      have hcSzS : c.1.length ≤ S := le_trans hcSz (Nat.div_le_self S (10 * n))
      cases hOut : b2Run Cfinal table with
      | true => exact hOut
      | false =>
          exfalso
          have hno := hInv.2 hOut
          apply hno
          refine ⟨encodeB2Circ n S c, length_encodeB2Circ hcV hcSzS, fun i hi => ?_⟩
          have hbe : (natToBitsBE uN.length i).length = n := by rw [length_natToBitsBE, huN]
          have hval : valBE (natToBitsBE uN.length i) = i := by
            rw [huN]; exact valBE_natToBitsBE hi
          exact (evalB2Circ_encodeB2Circ hcV hcSzS huN huS hbe).trans
            ((hcRun _ hbe).trans (congrArg (fun k => table[k]?.getD false) hval))
    · intro hNotSmall
      cases hOut : b2Run Cfinal table with
      | false => exact hOut
      | true =>
          exfalso
          apply hNotSmall
          rcases hInv.1 hOut with ⟨_, hAgreeAll⟩
          let cBits := r.2.2.map (fun u => (b2Wires r.1 table)[u]?.getD false)
          refine ⟨decodeB2Circ n S cBits, decodeB2Circ_valid hnPos cBits,
            le_of_eq (decodeB2Circ_length n S cBits), fun x hx => ?_⟩
          have hvalLt : valBE x < N := by dsimp only [N]; rw [← hx]; exact valBE_lt_two_pow x
          have h1 : evalB2Circ ((uN, uS), (cBits, natToBitsBE uN.length (valBE x))) =
              table[valBE x]?.getD false := hAgreeAll (valBE x) hvalLt
          have hbe : natToBitsBE uN.length (valBE x) = x := by rw [huN, ← hx, natToBitsBE_valBE]
          rw [hbe] at h1
          have h2 := evalB2Circ_eq_b2Run uN uS cBits x (by rw [hx, huN])
          rw [huN, huS] at h2
          exact h2.symm.trans h1

end MainTheorem

end R3H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3.H2 :=
  R3H2.r3_h2_main
