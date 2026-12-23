import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_R1

/-!
# Proof of `DisjointNPPairs.no_complete_disjoint_NP_pair.R1.H1`

Glaßer–Selman–Sengupta–Zhang [GSSZ04] symmetrization of complete disjoint NP pairs:
given any complete disjoint NP pair `(A, B)`, the symmetrized pair `(symA A B, symA B A)`
defined by `symA A B [] = false`, `symA A B (false :: x) = A x`, `symA A B (true :: x) = B x`
is a complete disjoint NP pair that is self-dual via head-bit negation `flipHead`.
-/

namespace OMA.DisjointNPSymmetrization

open ComplexityTheory BitstringEncoding Turing Computability StateTransition DisjointNPPairs

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihf ihg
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

private def pushList {K Λ σ : Type} (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) : TM2.Stmt (fun _ : K => Bool) Λ σ :=
  l.foldl (fun acc b => .push k (fun _ => b) acc) q

private lemma stepAux_pushList {K Λ σ : Type} [DecidableEq K] (k : K) (l : List Bool)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : ∀ _ : K, List Bool) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l ++ S k)) := by
  induction l generalizing q with
  | nil =>
      simp [pushList]
  | cons b t ih =>
      change TM2.stepAux (pushList k t (.push k (fun _ => b) q)) v S = _
      rw [ih (.push k (fun _ => b) q)]
      simp [TM2.stepAux]

private def pairEnc {α β : Type} (eα : α → List Bool) (eβ : β → List Bool) :
    α × β → List Bool :=
  fun p => delimit (eα p.1) ++ eβ p.2

private def unaryEnc : ℕ → List Bool := fun n => List.replicate n true

private def optEnc {α : Type} (eα : α → List Bool) : Option α → List Bool
  | none => []
  | some x => true :: eα x

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_listBool_length (w : List Bool) :
    (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons, ih]
      omega

private lemma delimit_append (u v : List Bool) :
    delimit (u ++ v) = (u.flatMap fun b => [true, b]) ++ delimit v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [delimit, ih]

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := by
  rw [bitEncode_listBool_cons]
  rfl

private lemma undelimit_eq_some_iff (z x w : List Bool) :
    undelimit z = some (x, w) ↔ z = delimit x ++ w := by
  constructor
  · intro h
    induction x generalizing z with
    | nil =>
        cases z with
        | nil => cases h
        | cons b rest =>
            cases b with
            | false =>
                simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl⟩
                rfl
            | true =>
                cases rest with
                | nil => cases h
                | cons b' rest' =>
                    simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
                    rcases h with ⟨⟨_, _⟩, _, hnil, _⟩
                    cases hnil
    | cons b x ih =>
        cases z with
        | nil => cases h
        | cons b0 rest =>
            cases b0 with
            | false =>
                simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hcons, _⟩
                cases hcons
            | true =>
                cases rest with
                | nil => cases h
                | cons b1 rest' =>
                    simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
                    rcases h with ⟨⟨x', w'⟩, hu, h1, h2⟩
                    injection h1 with hb hx
                    subst hb hx h2
                    simp only [delimit, List.cons_append]
                    rw [ih rest' hu]
  · rintro rfl
    exact undelimit_delimit x w

end Helpers

section OutputLengthBound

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

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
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
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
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
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

private def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

private lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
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

private lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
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

private def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

private lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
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

private lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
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

end SubroutineEmbedding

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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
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
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

private theorem tm2_comp
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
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
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_comp_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime eα eβ f))
    (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact tm2_comp m1 m2

end Composition

section MapSecond

private def mkH3 (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

private lemma update_mkH3_0 (s0 s0' s1 s2 : List Bool) :
    Function.update (mkH3 s0 s1 s2) 0 s0' = mkH3 s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_1 (s0 s1 s1' s2 : List Bool) :
    Function.update (mkH3 s0 s1 s2) 1 s1' = mkH3 s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH3_2 (s0 s1 s2 s2' : List Bool) :
    Function.update (mkH3 s0 s1 s2) 2 s2' = mkH3 s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

/-- Run a polynomial-time machine `hg` on the second component of a delimited pair, preserving
the first component verbatim. -/
private theorem tm2_mapSnd
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  let M := hg.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 3 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ : Fin 3 => Bool) M.Γ
      Λ := Fin 6 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 3 => Bool) (fun _ => (3 : Fin 6)) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.push (.inl 1) (fun _ => true)
                  (.pop (.inl 0) (fun s o => (o, s.2))
                    (.push (.inl 1) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0)))))
                (.push (.inl 1) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
        | .inl 1 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
        | .inl 2 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => hg.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl 3 =>
            .pop (.inr M.k₁) (fun s o => (o.map hg.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 2) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
        | .inl 4 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 4)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
        | .inl 5 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hsave : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState), mkStk (mkH3 (delimit u ++ rest) acc []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
          mkStk (mkH3 rest ((delimit u).reverse ++ acc) []) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit [] ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
              mkStk (mkH3 rest (false :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, List.cons_append, List.nil_append, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, show (some false == some true) = false from rfl,
            cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        simp only [delimit, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.length_nil]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit (b :: u) ++ rest) acc []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
              mkStk (mkH3 (delimit u ++ rest) (b :: true :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, delimit, List.cons_append, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          dsimp only [mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, Option.getD_some]
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_1]
          rfl
        have hrest := ih rest (b :: true :: acc)
        have hrev : (delimit u).reverse ++ b :: true :: acc = (delimit (b :: u)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevToScr : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 acc) (fun _ => [])⟩
        (some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 2), (none, M.initialState), mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 (x :: xs) s1 acc) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState), mkStk (mkH3 xs s1 (x :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_0, update_mkStk_inl, update_mkH3_2]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState),
          mkStk (mkH3 [] s1 xs) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkH3 [] s1 []) (initList M ((xs.reverse ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkH3 [] s1 []) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: xs)) (initList M (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
              mkStk (mkH3 [] s1 xs) (initList M ((x :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hunloadM : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
          mkStk (mkH3 [] s1 acc) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 4), (none, M.initialState),
          mkStk (mkH3 [] s1 (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ([].map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map hg.outputAlphabet.invFun)).stk M.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inr]
          congr 1; funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 acc) (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
              mkStk (mkH3 [] s1 (x :: acc)) (haltList M (xs.map hg.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((x :: xs).map hg.outputAlphabet.invFun)).stk M.k₁ =
              hg.outputAlphabet.invFun x :: xs.map hg.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl, update_mkH3_2]
          congr 1
          · congr 1; exact congrArg (· :: acc) (hg.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevOut : ∀ (xs s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 xs) (fun _ => [])⟩
        (some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) s1 []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc s1 []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro s1 acc
        have hstep : tm.step
            ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 acc s1 (x :: xs)) (fun _ => [])⟩ =
            some ⟨some (.inl 4), (none, M.initialState), mkStk (mkH3 (x :: acc) s1 xs) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_2, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih s1 (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestore : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc xs []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkH3 (xs.reverse ++ acc) [] []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkH3 acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 acc (x :: xs) []) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState), mkStk (mkH3 (x :: acc) xs []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkH3, Sum.elim]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inl, update_mkH3_1, update_mkStk_inl, update_mkH3_0]
          rfl
        have hrest := ih (x :: acc)
        have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + hg.time + Polynomial.C 2 * outputPoly hg
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      let u := eα a
      let v := eβ b
      let y := eγ (g b)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some (.inl 0), (none, M.initialState),
            mkStk (mkH3 (delimit u ++ v) [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, v]; try rfl)
        | inr j => rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairEnc eα eγ (a, g b))) =
          ⟨none, (none, M.initialState),
            mkStk (mkH3 (delimit u ++ y) [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl i => fin_cases i <;> (simp [tm, mkStk, mkH3, pairEnc, u, y]; try rfl)
        | inr j => rfl
      have hinit_nil : (initList M ([].map hg.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hp1 := hsave u v []
      rw [List.append_nil] at hp1
      have hp2 := hrevToScr v (delimit u).reverse []
      rw [List.append_nil] at hp2
      have hp3 := hloadM v.reverse (delimit u).reverse []
      rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
      have hp4_raw := hg.outputsFun b
      have hp4 : EvalsToInTime tm.step
          ⟨some (.inr M.main), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (initList M (v.map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.inl 3), (none, M.initialState),
            mkStk (mkH3 [] (delimit u).reverse [])
              (haltList M (y.map hg.outputAlphabet.invFun)).stk⟩)
          (hg.time.eval v.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embed (Γ_H := fun _ : Fin 3 => Bool)
          (fun _ => (3 : Fin 6)) tm.m (fun _ => rfl) (none, M.initialState).1
          (mkH3 [] (delimit u).reverse []) hp4_raw.steps M.main M.initialState M.initialState
          _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 := hunloadM y (delimit u).reverse []
      rw [List.append_nil] at hp5
      have hp6 := hrevOut y.reverse (delimit u).reverse []
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp6
      have hp7 := hrestore (delimit u).reverse y
      rw [List.reverse_reverse, List.length_reverse] at hp7
      have hchain := (((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc eα eβ (a, b)).length
      have hn : n = 2 * u.length + 1 + v.length := by
        change (delimit u ++ v).length = _
        rw [List.length_append, length_delimit]
      have hvle : v.length ≤ n := by omega
      have htime_le : hg.time.eval v.length ≤ hg.time.eval n := poly_eval_mono hg.time hvle
      have hyle : y.length ≤ (outputPoly hg).eval n :=
        (output_length_le_outputPoly hg b).trans (poly_eval_mono (outputPoly hg) hvle)
      have hdel : (delimit u).length = 2 * u.length + 1 := length_delimit u
      have hbound :
          ((delimit u).length + 1) + ((y.length + 1) + ((y.length + 1) +
            (hg.time.eval v.length + ((v.length + 1) + ((v.length + 1) + (u.length + 1)))))) ≤
            T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_mapSnd_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {g : β → γ} (hg : Nonempty (TM2ComputableInPolyTime eβ eγ g)) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eα eγ) (fun p => (p.1, g p.2))) := by
  obtain ⟨m⟩ := hg
  exact tm2_mapSnd m

end MapSecond

section UnaryPoly

private def mkH2 (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
  | 0 => s0
  | 1 => s1

private lemma update_mkH2_0 (s0 s0' s1 : List Bool) :
    Function.update (mkH2 s0 s1) 0 s0' = mkH2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH2_1 (s0 s1 s1' : List Bool) :
    Function.update (mkH2 s0 s1) 1 s1' = mkH2 s0 s1' := by
  funext k; fin_cases k <;> rfl

private def mkH4 (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private lemma update_mkH4_0 (s0 s0' s1 s2 s3 : List Bool) :
    Function.update (mkH4 s0 s1 s2 s3) 0 s0' = mkH4 s0' s1 s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_1 (s0 s1 s1' s2 s3 : List Bool) :
    Function.update (mkH4 s0 s1 s2 s3) 1 s1' = mkH4 s0 s1' s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_2 (s0 s1 s2 s2' s3 : List Bool) :
    Function.update (mkH4 s0 s1 s2 s3) 2 s2' = mkH4 s0 s1 s2' s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH4_3 (s0 s1 s2 s3 s3' : List Bool) :
    Function.update (mkH4 s0 s1 s2 s3) 3 s3' = mkH4 s0 s1 s2 s3' := by
  funext k; fin_cases k <;> rfl

private theorem unary_const (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun _ : ℕ => c)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) (pushList () (List.replicate c true) .halt))) }
  have hrun : ∀ n : ℕ,
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => List.replicate n true⟩
        (some ⟨none, none, fun _ => List.replicate c true⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => List.replicate c true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rw [stepAux_pushList]
          simp only [TM2.stepAux]
          congr 1; congr 1; funext k; cases k; simp
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        have hstep : tm.step ⟨some (), none, fun _ => true :: List.replicate n true⟩ =
            some ⟨some (), none, fun _ => List.replicate n true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some (), none, fun _ => List.replicate n true⟩ := by
        change initList tm (List.map id (List.replicate n true)) = _
        rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (unaryEnc c)) =
          ⟨none, none, fun _ => List.replicate c true⟩ := by
        change haltList tm (List.map id (List.replicate c true)) = _
        rw [List.map_id]; rfl
      have h := hrun n
      rw [← hinit, ← hhalt] at h
      have hbound : n + 1 ≤ (Polynomial.X + Polynomial.C 1).eval (unaryEnc n).length := by
        simp [unaryEnc]
      exact evalsToInTime_mono h hbound }⟩

private theorem unary_dup :
    Nonempty (TM2ComputableInPolyTime unaryEnc (pairEnc unaryEnc unaryEnc) (fun n : ℕ => (n, n))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.push 2 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 1))))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 1))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (n m : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (List.replicate n true) (List.replicate m true) (List.replicate m true)⟩
        (some ⟨some 1, none,
          mkH3 [] (List.replicate (n + m) true) (false :: List.replicate (n + m) true)⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro m
        have hstep : tm.step
            ⟨some 0, none, mkH3 [] (List.replicate m true) (List.replicate m true)⟩ =
            some ⟨some 1, none,
              mkH3 [] (List.replicate m true) (false :: List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_0, update_mkH3_2]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro m
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (true :: List.replicate n true) (List.replicate m true) (List.replicate m true)⟩ =
            some ⟨some 0, none,
              mkH3 (List.replicate n true) (List.replicate (m + 1) true) (List.replicate (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_0, update_mkH3_1, update_mkH3_2,
            List.replicate_succ]
          rfl
        have hrest := ih (m + 1)
        have hadd : n + (m + 1) = n + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (k : ℕ) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 [] (List.replicate k true) (delimit [] ++ acc)⟩
        (some ⟨none, none, mkH3 [] [] (delimit (List.replicate k true) ++ acc)⟩)
        (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro acc
        have hstep : tm.step ⟨some 1, none, mkH3 [] [] (delimit [] ++ acc)⟩ =
            some ⟨none, none, mkH3 [] [] (delimit [] ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro acc
        have hstep : tm.step
            ⟨some 1, none, mkH3 [] (true :: List.replicate k true) (delimit [] ++ acc)⟩ =
            some ⟨some 1, none, mkH3 [] (List.replicate k true) (true :: true :: delimit [] ++ acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_1, update_mkH3_2, List.cons_append]
          rfl
        have hpush : ∀ (m : ℕ) (s : List Bool),
            EvalsToInTime tm.step
              ⟨some 1, none, mkH3 [] (List.replicate m true) s⟩
              (some ⟨none, none, mkH3 [] [] ((List.replicate m true).flatMap (fun b => [true, b]) ++ s)⟩)
              (m + 1) := by
          intro m
          induction m with
          | zero =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil,
                  List.tail_nil, Option.isSome_none, cond_false, update_mkH3_1]
                rfl
              exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
          | succ m ihm =>
              intro s
              have hs : tm.step ⟨some 1, none, mkH3 [] (true :: List.replicate m true) s⟩ =
                  some ⟨some 1, none, mkH3 [] (List.replicate m true) (true :: true :: s)⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons,
                  List.tail_cons, Option.isSome_some, cond_true, update_mkH3_1, update_mkH3_2]
                rfl
              have hr := ihm (true :: true :: s)
              have heq : (List.replicate m true).flatMap (fun b => [true, b]) ++ true :: true :: s =
                  (List.replicate (m + 1) true).flatMap (fun b => [true, b]) ++ s := by
                clear hs hr ihm
                induction m with
                | zero => rfl
                | succ m ih2 =>
                    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append,
                      List.nil_append] at ih2 ⊢
                    rw [ih2]
              rw [heq] at hr
              exact evalsToInTime_step hs hr
        have h := hpush (k + 1) (delimit [] ++ acc)
        have hdel : (List.replicate (k + 1) true).flatMap (fun b => [true, b]) ++ (delimit [] ++ acc) =
            delimit (List.replicate (k + 1) true) ++ acc := by
          rw [← List.append_assoc, ← delimit_append, List.append_nil]
        rw [hdel] at h
        exact h
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun n => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (unaryEnc n)) =
          ⟨some 0, none, mkH3 (List.replicate n true) [] []⟩ := by
        change initList tm (List.map id (List.replicate n true)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (n, n))) =
          ⟨none, none, mkH3 [] [] (delimit (List.replicate n true) ++ List.replicate n true)⟩ := by
        change haltList tm (List.map id (delimit (List.replicate n true) ++ List.replicate n true)) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 n 0
      simp only [Nat.add_zero, List.replicate_zero] at h1
      have h2 := hp1 n (List.replicate n true)
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hbound : n + 1 + (n + 1) ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (unaryEnc n).length := by
        simp [unaryEnc]; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_swap :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) (pairEnc unaryEnc unaryEnc)
      (fun p : ℕ × ℕ => (p.2, p.1))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.push 2 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 2 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit (List.replicate a true) ++ rest) (List.replicate m true) []⟩
        (some ⟨some 1, none, mkH3 rest (List.replicate (a + m) true) []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH3 (delimit [] ++ rest) (List.replicate m true) []⟩ =
            some ⟨some 1, none, mkH3 rest (List.replicate m true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH3, List.head?_cons, List.tail_cons, 
            update_mkH3_0]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH3 (delimit (true :: List.replicate a true) ++ rest) (List.replicate m true) []⟩ =
            some ⟨some 0, none,
              mkH3 (delimit (List.replicate a true) ++ rest) (List.replicate (m + 1) true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH3,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, update_mkH3_0,
            update_mkH3_1, List.replicate_succ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (a m : ℕ) (s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 (List.replicate a true) (List.replicate m true)⟩
        (some ⟨some 2, none, mkH3 s0 [] (false :: List.replicate (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m s0
        have hstep : tm.step ⟨some 1, none, mkH3 s0 [] (List.replicate m true)⟩ =
            some ⟨some 2, none, mkH3 s0 [] (false :: List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_1, update_mkH3_2]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m s0
        have hstep : tm.step
            ⟨some 1, none, mkH3 s0 (true :: List.replicate a true) (List.replicate m true)⟩ =
            some ⟨some 1, none, mkH3 s0 (List.replicate a true) (List.replicate (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_1, update_mkH3_2, List.replicate_succ]
          rfl
        have hrest := ih (m + 1) s0
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (b : ℕ) (s : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 (List.replicate b true) [] s⟩
        (some ⟨none, none, mkH3 [] [] ((List.replicate b true).flatMap (fun x => [true, x]) ++ s)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 [] [] s⟩ = some ⟨none, none, mkH3 [] [] s⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s
        have hstep : tm.step ⟨some 2, none, mkH3 (true :: List.replicate b true) [] s⟩ =
            some ⟨some 2, none, mkH3 (List.replicate b true) [] (true :: true :: s)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_0, update_mkH3_2]
          rfl
        have hrest := ih (true :: true :: s)
        have heq : (List.replicate b true).flatMap (fun x => [true, x]) ++ true :: true :: s =
            (List.replicate (b + 1) true).flatMap (fun x => [true, x]) ++ s := by
          clear hstep hrest ih
          induction b with
          | zero => rfl
          | succ b ih2 =>
              simp only [List.replicate_succ, List.flatMap_cons, List.cons_append,
                List.nil_append] at ih2 ⊢
              rw [ih2]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH3 (delimit (List.replicate a true) ++ List.replicate b true) [] []⟩ := by
        change initList tm (List.map id _) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (b, a))) =
          ⟨none, none, mkH3 [] [] (delimit (List.replicate b true) ++ List.replicate a true)⟩ := by
        change haltList tm (List.map id _) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (List.replicate b true)
      have h2 := hp1 a 0 (List.replicate b true)
      simp only [Nat.add_zero, List.replicate_zero] at h1 h2
      have h3 := hp2 b (false :: List.replicate a true)
      have hdel : (List.replicate b true).flatMap (fun x => [true, x]) ++ (false :: List.replicate a true) =
          delimit (List.replicate b true) ++ List.replicate a true := by
        change _ ++ (delimit [] ++ List.replicate a true) = _
        rw [← List.append_assoc, ← delimit_append, List.append_nil]
      rw [hdel] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1 + (a + 1)) ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval
            (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_add_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 + p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit (List.replicate a true) ++ rest) (List.replicate m true)⟩
        (some ⟨some 1, none, mkH2 rest (List.replicate (a + m) true)⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit [] ++ rest) (List.replicate m true)⟩ =
            some ⟨some 1, none, mkH2 rest (List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH2, List.head?_cons, List.tail_cons, 
            update_mkH2_0]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH2 (delimit (true :: List.replicate a true) ++ rest) (List.replicate m true)⟩ =
            some ⟨some 0, none,
              mkH2 (delimit (List.replicate a true) ++ rest) (List.replicate (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH2,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, update_mkH2_0,
            update_mkH2_1, List.replicate_succ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (b m : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (List.replicate b true) (List.replicate m true)⟩
        (some ⟨none, none, mkH2 [] (List.replicate (b + m) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro m
        have hstep : tm.step ⟨some 1, none, mkH2 [] (List.replicate m true)⟩ =
            some ⟨none, none, mkH2 [] (List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro m
        have hstep : tm.step
            ⟨some 1, none, mkH2 (true :: List.replicate b true) (List.replicate m true)⟩ =
            some ⟨some 1, none, mkH2 (List.replicate b true) (List.replicate (m + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_0, update_mkH2_1, List.replicate_succ]
          rfl
        have hrest := ih (m + 1)
        have hadd : b + (m + 1) = b + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH2 (delimit (List.replicate a true) ++ List.replicate b true) []⟩ := by
        change initList tm (List.map id _) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (unaryEnc (a + b))) =
          ⟨none, none, mkH2 [] (List.replicate (a + b) true)⟩ := by
        change haltList tm (List.map id _) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (List.replicate b true)
      simp only [Nat.add_zero, List.replicate_zero] at h1
      have h2 := hp1 b a
      rw [Nat.add_comm b a] at h2
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc unaryEnc unaryEnc (a, b)).length = 2 * a + 1 + b := by
        simp [pairEnc, unaryEnc, length_delimit]
      have hbound : b + 1 + (a + 1) ≤
          (Polynomial.X + Polynomial.C 2).eval (pairEnc unaryEnc unaryEnc (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_mul_pair :
    Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc
      (fun p : ℕ × ℕ => p.1 * p.2)) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 3
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true) (.goto fun _ => 0)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 2))
                (.load (fun _ => none) (.goto fun _ => 4)))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun _ => true)
                  (.push 3 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3)))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 4))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH4 (delimit (List.replicate a true) ++ rest) (List.replicate m true) [] []⟩
        (some ⟨some 1, none, mkH4 rest (List.replicate (a + m) true) [] []⟩)
        (a + 1) := by
    intro a
    induction a with
    | zero =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none, mkH4 (delimit [] ++ rest) (List.replicate m true) [] []⟩ =
            some ⟨some 1, none, mkH4 rest (List.replicate m true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH4, List.head?_cons, List.tail_cons, 
            update_mkH4_0]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro m rest
        have hstep : tm.step
            ⟨some 0, none,
              mkH4 (delimit (true :: List.replicate a true) ++ rest) (List.replicate m true) [] []⟩ =
            some ⟨some 0, none,
              mkH4 (delimit (List.replicate a true) ++ rest) (List.replicate (m + 1) true) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH4,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, update_mkH4_0,
            update_mkH4_1, List.replicate_succ]
          rfl
        have hrest := ih (m + 1) rest
        have hadd : a + (m + 1) = a + 1 + m := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopyB : ∀ (b c acc : ℕ) (s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH4 (List.replicate b true) s1 (List.replicate c true) (List.replicate acc true)⟩
        (some ⟨some 3, none, mkH4 [] s1 (List.replicate (b + c) true) (List.replicate (b + acc) true)⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none, mkH4 [] s1 (List.replicate c true) (List.replicate acc true)⟩ =
            some ⟨some 3, none, mkH4 [] s1 (List.replicate c true) (List.replicate acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_0]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c acc s1
        have hstep : tm.step
            ⟨some 2, none,
              mkH4 (true :: List.replicate b true) s1 (List.replicate c true) (List.replicate acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (List.replicate b true) s1 (List.replicate (c + 1) true) (List.replicate (acc + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH4_0, update_mkH4_2, update_mkH4_3,
            List.replicate_succ]
          rfl
        have hrest := ih (c + 1) (acc + 1) s1
        have h1 : b + (c + 1) = b + 1 + c := by omega
        have h2 : b + (acc + 1) = b + 1 + acc := by omega
        rw [h1, h2] at hrest
        exact evalsToInTime_step hstep hrest
  have hrestoreB : ∀ (b c : ℕ) (s1 s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH4 (List.replicate c true) s1 (List.replicate b true) s3⟩
        (some ⟨some 1, none, mkH4 (List.replicate (b + c) true) s1 [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro c s1 s3
        have hstep : tm.step ⟨some 3, none, mkH4 (List.replicate c true) s1 [] s3⟩ =
            some ⟨some 1, none, mkH4 (List.replicate c true) s1 [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_2]
          rfl
        simp only [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro c s1 s3
        have hstep : tm.step
            ⟨some 3, none, mkH4 (List.replicate c true) s1 (true :: List.replicate b true) s3⟩ =
            some ⟨some 3, none, mkH4 (List.replicate (c + 1) true) s1 (List.replicate b true) s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH4_2, update_mkH4_0, List.replicate_succ]
          rfl
        have hrest := ih (c + 1) s1 s3
        have h1 : b + (c + 1) = b + 1 + c := by omega
        rw [h1] at hrest
        exact evalsToInTime_step hstep hrest
  have houter : ∀ (a b acc : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH4 (List.replicate b true) (List.replicate a true) [] (List.replicate acc true)⟩
        (some ⟨some 4, none, mkH4 (List.replicate b true) [] [] (List.replicate (a * b + acc) true)⟩)
        (a * (2 * b + 3) + 1) := by
    intro a
    induction a with
    | zero =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none, mkH4 (List.replicate b true) [] [] (List.replicate acc true)⟩ =
            some ⟨some 4, none, mkH4 (List.replicate b true) [] [] (List.replicate acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_1]
          rfl
        simp only [Nat.zero_add, Nat.zero_mul]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ a ih =>
        intro b acc
        have hstep : tm.step
            ⟨some 1, none,
              mkH4 (List.replicate b true) (true :: List.replicate a true) [] (List.replicate acc true)⟩ =
            some ⟨some 2, none,
              mkH4 (List.replicate b true) (List.replicate a true) [] (List.replicate acc true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH4_1]
          rfl
        have h1 := hcopyB b 0 acc (List.replicate a true)
        simp only [Nat.add_zero, List.replicate_zero] at h1
        have h2 := hrestoreB b 0 (List.replicate a true) (List.replicate (b + acc) true)
        simp only [Nat.add_zero, List.replicate_zero] at h2
        have h3 := ih b (b + acc)
        have hmul : a * b + (b + acc) = (a + 1) * b + acc := by ring
        rw [hmul] at h3
        have hchain := evalsToInTime_step hstep ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3)
        have hbound : a * (2 * b + 3) + 1 + (b + 1 + (b + 1)) + 1 ≤ (a + 1) * (2 * b + 3) + 1 := by
          ring_nf; omega
        exact evalsToInTime_mono hchain hbound
  have hdrain : ∀ (b : ℕ) (s3 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH4 (List.replicate b true) [] [] s3⟩
        (some ⟨none, none, mkH4 [] [] [] s3⟩)
        (b + 1) := by
    intro b
    induction b with
    | zero =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 [] [] [] s3⟩ =
            some ⟨none, none, mkH4 [] [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ b ih =>
        intro s3
        have hstep : tm.step ⟨some 4, none, mkH4 (true :: List.replicate b true) [] [] s3⟩ =
            some ⟨some 4, none, mkH4 (List.replicate b true) [] [] s3⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH4_0]
          rfl
        exact evalsToInTime_step hstep (ih s3)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (pairEnc unaryEnc unaryEnc (a, b))) =
          ⟨some 0, none, mkH4 (delimit (List.replicate a true) ++ List.replicate b true) [] [] []⟩ := by
        change initList tm (List.map id _) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (unaryEnc (a * b))) =
          ⟨none, none, mkH4 [] [] [] (List.replicate (a * b) true)⟩ := by
        change haltList tm (List.map id _) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a 0 (List.replicate b true)
      have h2 := houter a b 0
      simp only [Nat.add_zero, List.replicate_zero] at h1 h2
      have h3 := hdrain b (List.replicate (a * b) true)
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      let n := (pairEnc unaryEnc unaryEnc (a, b)).length
      have hn : n = 2 * a + 1 + b := by simp [n, pairEnc, unaryEnc, length_delimit]
      have ha : a ≤ n := by omega
      have hb : b ≤ n := by omega
      have hab : a * b ≤ n * n := Nat.mul_le_mul ha hb
      have hbound : b + 1 + (a * (2 * b + 3) + 1 + (a + 1)) ≤
          (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3).eval n := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, 
          Polynomial.eval_C, Polynomial.eval_X, sq]
        have hstep1 : a * (2 * b + 3) = 2 * (a * b) + 3 * a := by ring
        omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem unary_comb {f g : ℕ → ℕ} {op : ℕ × ℕ → ℕ}
    (hf : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc f))
    (hg : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc g))
    (hop : Nonempty (TM2ComputableInPolyTime (pairEnc unaryEnc unaryEnc) unaryEnc op)) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n => op (f n, g n))) := by
  have h1 := tm2_comp_nonempty unary_dup (tm2_mapSnd_nonempty (eα := unaryEnc) hf)
  have h2 := tm2_comp_nonempty h1 unary_swap
  have h3 := tm2_comp_nonempty h2 (tm2_mapSnd_nonempty (eα := unaryEnc) hg)
  have h4 := tm2_comp_nonempty h3 hop
  exact h4

private theorem unary_pow (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n ^ k)) := by
  induction k with
  | zero => simpa using unary_const 1
  | succ k ih =>
      have hid : Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => n)) :=
        ⟨idComputableInPolyTime unaryEnc⟩
      have h := unary_comb ih hid unary_mul_pair
      simpa [pow_succ] using h

private theorem unary_eval_poly (p : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime unaryEnc unaryEnc (fun n : ℕ => p.eval n)) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
      simpa only [Polynomial.eval_add] using unary_comb ihf ihg unary_add_pair
  | monomial k c =>
      simpa only [Polynomial.eval_monomial] using
        unary_comb (unary_const c) (unary_pow k) unary_mul_pair

end UnaryPoly

section GenericCombinators

private lemma bitEncode_listBool_append (u v : List Bool) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  induction u with
  | nil => rfl
  | cons b t ih =>
      simp only [List.cons_append, bitEncode_listBool_cons, ih]

private lemma flatMap_delimit_reverse_cons (b : Bool) (t s : List Bool) :
    ((t.reverse.flatMap fun x => [true, x]) ++ (true :: b :: s)) =
      (((b :: t).reverse.flatMap fun x => [true, x]) ++ s) := by
  simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

private lemma flatMap_delimit_append_false (u s : List Bool) :
    ((u.flatMap fun x => [true, x]) ++ (false :: s)) = delimit u ++ s := by
  change (u.flatMap fun x => [true, x]) ++ (delimit [] ++ s) = delimit u ++ s
  rw [← List.append_assoc, ← delimit_append, List.append_nil]

/-- Generic duplication: `a ↦ (a, a)` under any `Bool` encoding `eα`. -/
private theorem tm2_dup {α : Type} {eα : α → List Bool} :
    Nonempty (TM2ComputableInPolyTime eα (pairEnc eα eα) (fun a => (a, a))) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 1 (fun v => v.getD false)
                  (.push 2 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (u acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 u acc acc⟩
        (some ⟨some 1, none, mkH3 [] (u.reverse ++ acc) (u.reverse ++ acc)⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkH3 [] acc acc⟩ =
            some ⟨some 1, none, mkH3 [] acc acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro acc
        have hstep : tm.step ⟨some 0, none, mkH3 (b :: t) acc acc⟩ =
            some ⟨some 0, none, mkH3 t (b :: acc) (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_0, update_mkH3_1,
            update_mkH3_2]
          rfl
        have hrest := ih (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (r s0 s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 s0 s1 r⟩
        (some ⟨some 2, none, mkH3 (false :: (r.reverse ++ s0)) s1 []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 []⟩ =
            some ⟨some 2, none, mkH3 (false :: s0) s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_2, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 s1
        have hstep : tm.step ⟨some 1, none, mkH3 s0 s1 (b :: t)⟩ =
            some ⟨some 1, none, mkH3 (b :: s0) s1 t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_2, update_mkH3_0]
          rfl
        have hrest := ih (b :: s0) s1
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (r s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 s0 r []⟩
        (some ⟨none, none, mkH3 ((r.reverse.flatMap fun x => [true, x]) ++ s0) [] []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 [] []⟩ =
            some ⟨none, none, mkH3 s0 [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0
        have hstep : tm.step ⟨some 2, none, mkH3 s0 (b :: t) []⟩ =
            some ⟨some 2, none, mkH3 (true :: b :: s0) t []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_1, update_mkH3_0]
          rfl
        have hrest := ih (true :: b :: s0)
        rw [flatMap_delimit_reverse_cons] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a => by
      set u := eα a
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun u) =
          ⟨some 0, none, mkH3 u [] []⟩ := by
        change initList tm (List.map id u) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairEnc eα eα (a, a))) =
          ⟨none, none, mkH3 (delimit u ++ u) [] []⟩ := by
        change haltList tm (List.map id (delimit u ++ u)) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 u []
      simp only [List.append_nil] at h1
      have h2 := hp1 u.reverse [] u.reverse
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have h3 := hp2 u.reverse (false :: u)
      simp only [List.reverse_reverse, List.length_reverse, flatMap_delimit_append_false] at h3
      have hchain := (h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3
      rw [← hinit, ← hhalt] at hchain
      have hbound : (u.length + 1) + ((u.length + 1) + (u.length + 1)) ≤
          (Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval u.length := by
        simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Generic pair swap: `(a, b) ↦ (b, a)` under any `Bool` encodings `eα, eβ`. -/
private theorem tm2_swapPair {α β : Type} {eα : α → List Bool} {eβ : β → List Bool} :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eβ eα) Prod.swap) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 3))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH3 (delimit u ++ rest) acc []⟩
        (some ⟨some 1, none, mkH3 rest (u.reverse ++ acc) []⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH3 (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkH3 rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH3, List.head?_cons, List.tail_cons, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH3 (delimit (b :: t) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkH3 (delimit t ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH3,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH3_0, update_mkH3_1]
          rfl
        have hrest := ih rest (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (v s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 v s1 acc⟩
        (some ⟨some 2, none, mkH3 [] s1 (v.reverse ++ acc)⟩)
        (v.length + 1) := by
    intro v
    induction v with
    | nil =>
        intro s1 acc
        have hstep : tm.step ⟨some 1, none, mkH3 [] s1 acc⟩ =
            some ⟨some 2, none, mkH3 [] s1 acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s1 acc
        have hstep : tm.step ⟨some 1, none, mkH3 (b :: t) s1 acc⟩ =
            some ⟨some 1, none, mkH3 t s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_0, update_mkH3_2]
          rfl
        have hrest := ih s1 (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (r s0 s2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 s0 r s2⟩
        (some ⟨some 3, none, mkH3 (false :: (r.reverse ++ s0)) [] s2⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0 s2
        have hstep : tm.step ⟨some 2, none, mkH3 s0 [] s2⟩ =
            some ⟨some 3, none, mkH3 (false :: s0) [] s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_1, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 s2
        have hstep : tm.step ⟨some 2, none, mkH3 s0 (b :: t) s2⟩ =
            some ⟨some 2, none, mkH3 (b :: s0) t s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_1, update_mkH3_0]
          rfl
        have hrest := ih (b :: s0) s2
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp3 : ∀ (r s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH3 s0 [] r⟩
        (some ⟨none, none, mkH3 ((r.reverse.flatMap fun x => [true, x]) ++ s0) [] []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 3, none, mkH3 s0 [] []⟩ =
            some ⟨none, none, mkH3 s0 [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_2]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0
        have hstep : tm.step ⟨some 3, none, mkH3 s0 [] (b :: t)⟩ =
            some ⟨some 3, none, mkH3 (true :: b :: s0) [] t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_2, update_mkH3_0]
          rfl
        have hrest := ih (true :: b :: s0)
        rw [flatMap_delimit_reverse_cons] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      set u := eα a
      set v := eβ b
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (pairEnc eα eβ (a, b))) =
          ⟨some 0, none, mkH3 (delimit u ++ v) [] []⟩ := by
        change initList tm (List.map id (delimit u ++ v)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (pairEnc eβ eα (b, a))) =
          ⟨none, none, mkH3 (delimit v ++ u) [] []⟩ := by
        change haltList tm (List.map id (delimit v ++ u)) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 u v []
      simp only [List.append_nil] at h1
      have h2 := hp1 v u.reverse []
      simp only [List.append_nil] at h2
      have h3 := hp2 u.reverse [] v.reverse
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
      have h4 := hp3 v.reverse (false :: u)
      simp only [List.reverse_reverse, List.length_reverse, flatMap_delimit_append_false] at h4
      have hchain := ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans _ _ _ _ _ _ h4
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc eα eβ (a, b)).length = 2 * u.length + 1 + v.length := by
        simp [pairEnc, length_delimit, u, v]
      have hbound :
          (v.length + 1) + ((u.length + 1) + ((v.length + 1) + (u.length + 1))) ≤
            (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (pairEnc eα eβ (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem tm2_mapFst_nonempty
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → γ} (hf : Nonempty (TM2ComputableInPolyTime eα eγ f)) :
    Nonempty (TM2ComputableInPolyTime (pairEnc eα eβ) (pairEnc eγ eβ) (fun p => (f p.1, p.2))) := by
  have h1 := tm2_comp_nonempty (tm2_swapPair (eα := eα) (eβ := eβ)) (tm2_mapSnd_nonempty (eα := eβ) hf)
  exact tm2_comp_nonempty h1 (tm2_swapPair (eα := eβ) (eβ := eγ))

end GenericCombinators

section UPClosureMachines

/-- Compute list length in unary from `bitEncode w`. -/
private theorem tm2_listLenUnary :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) unaryEnc
      (List.length : List Bool → ℕ)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.pop 0 (fun _ _ => none)
                  (.pop 0 (fun _ _ => none)
                    (.push 1 (fun _ => true)
                      (.load (fun _ => none) (.goto fun _ => 0)))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (w : List Bool) (m : ℕ),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (bitEncode w) (List.replicate m true)⟩
        (some ⟨some 1, none, mkH2 [] (List.replicate (w.length + m) true)⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro m
        have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode ([] : List Bool)) (List.replicate m true)⟩ =
            some ⟨some 1, none, mkH2 [] (List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, mkH2,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro m
        have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode (b :: t)) (List.replicate m true)⟩ =
            some ⟨some 0, none, mkH2 (bitEncode t) (List.replicate (m + 1) true)⟩ := by
          rw [bitEncode_listBool_cons]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_0, update_mkH2_1, List.replicate_succ]
          rfl
        have hrest := ih (m + 1)
        have hadd : t.length + (m + 1) = (b :: t).length + m := by simp; omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (n k : ℕ),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (List.replicate k true) (List.replicate n true)⟩
        (some ⟨none, none, mkH2 (List.replicate (n + k) true) []⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro k
        have hstep : tm.step ⟨some 1, none, mkH2 (List.replicate k true) []⟩ =
            some ⟨none, none, mkH2 (List.replicate k true) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1]
          rfl
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro k
        have hstep : tm.step
            ⟨some 1, none, mkH2 (List.replicate k true) (true :: List.replicate n true)⟩ =
            some ⟨some 1, none, mkH2 (List.replicate (k + 1) true) (List.replicate n true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_1, update_mkH2_0, List.replicate_succ]
          rfl
        have hrest := ih (k + 1)
        have hadd : n + (k + 1) = n + 1 + k := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun w => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode w)) =
          ⟨some 0, none, mkH2 (bitEncode w) []⟩ := by
        change initList tm (List.map id (bitEncode w)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (unaryEnc w.length)) =
          ⟨none, none, mkH2 (List.replicate w.length true) []⟩ := by
        change haltList tm (List.map id (List.replicate w.length true)) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 w 0
      simp only [Nat.add_zero, List.replicate_zero] at h1
      have h2 := hp1 w.length 0
      simp only [Nat.add_zero, List.replicate_zero] at h2
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hbound : (w.length + 1) + (w.length + 1) ≤
          (Polynomial.X + Polynomial.C 2).eval (bitEncode w).length := by
        rw [bitEncode_listBool_length]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Compare two unary numbers and conjoin with a Boolean flag: `(r, (m, k)) ↦ decide (k ≤ m) && r`. -/
private theorem tm2_checkLeAndBool :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc))
      (bitEncode : Bool → List Bool)
      (fun p : Bool × ℕ × ℕ => decide (p.2.2 ≤ p.2.1) && p.1)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ _ => none)
              (.pop 0 (fun _ o => o)
                (.pop 0 (fun v _ => v)
                  (.branch (fun v => v == some true)
                    (.load (fun _ => none) (.goto fun _ => 1))
                    (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.push 1 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 1))))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.pop 1 (fun _ o => o)
                  (.branch (fun v => v.isSome)
                    (.load (fun _ => none) (.goto fun _ => 2))
                    (.load (fun _ => none) (.goto fun _ => 4))))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 3))
                (.push 0 (fun _ => true)
                  (.load (fun _ => none) .halt)))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 4))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) .halt))) }
  have hp1 : ∀ (m a : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (delimit (List.replicate m true) ++ rest) (List.replicate a true)⟩
        (some ⟨some 2, none, mkH2 rest (List.replicate (m + a) true)⟩)
        (m + 1) := by
    intro m
    induction m with
    | zero =>
        intro a rest
        have hstep : tm.step
            ⟨some 1, none, mkH2 (delimit [] ++ rest) (List.replicate a true)⟩ =
            some ⟨some 2, none, mkH2 rest (List.replicate a true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH2, List.head?_cons, List.tail_cons, update_mkH2_0]
          rfl
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ m ih =>
        intro a rest
        have hstep : tm.step
            ⟨some 1, none,
              mkH2 (delimit (true :: List.replicate m true) ++ rest) (List.replicate a true)⟩ =
            some ⟨some 1, none,
              mkH2 (delimit (List.replicate m true) ++ rest) (List.replicate (a + 1) true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH2,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, update_mkH2_0,
            update_mkH2_1, List.replicate_succ]
          rfl
        have hrest := ih (a + 1) rest
        have hadd : m + (a + 1) = m + 1 + a := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hp3 : ∀ (s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH2 [] s1⟩
        (some ⟨none, none, mkH2 [true] []⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        have hstep : tm.step ⟨some 3, none, mkH2 [] []⟩ =
            some ⟨none, none, mkH2 [true] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        have hstep : tm.step ⟨some 3, none, mkH2 [] (b :: t)⟩ =
            some ⟨some 3, none, mkH2 [] t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_1]
          rfl
        exact evalsToInTime_step hstep ih
  have hp4 : ∀ (s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH2 s0 []⟩
        (some ⟨none, none, mkH2 [false] []⟩)
        (s0.length + 1) := by
    intro s0
    induction s0 with
    | nil =>
        have hstep : tm.step ⟨some 4, none, mkH2 [] []⟩ =
            some ⟨none, none, mkH2 [false] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        have hstep : tm.step ⟨some 4, none, mkH2 (b :: t) []⟩ =
            some ⟨some 4, none, mkH2 t []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep ih
  have hp2 : ∀ (k m : ℕ),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH2 (List.replicate k true) (List.replicate m true)⟩
        (some ⟨none, none, mkH2 [decide (k ≤ m)] []⟩)
        (k + m + 2) := by
    intro k
    induction k with
    | zero =>
        intro m
        have hstep : tm.step ⟨some 2, none, mkH2 [] (List.replicate m true)⟩ =
            some ⟨some 3, none, mkH2 [] (List.replicate m true)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        have hchain := evalsToInTime_step hstep (hp3 (List.replicate m true))
        have hbound : (List.replicate m true).length + 1 + 1 ≤ 0 + m + 2 := by simp
        have hdec : decide (0 ≤ m) = true := by simp
        rw [hdec]
        exact evalsToInTime_mono hchain hbound
    | succ k ih =>
        intro m
        cases m with
        | zero =>
            have hstep : tm.step ⟨some 2, none, mkH2 (true :: List.replicate k true) []⟩ =
                some ⟨some 4, none, mkH2 (List.replicate k true) []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons,
                List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some,
                Option.isSome_none, cond_true, cond_false, update_mkH2_0, update_mkH2_1]
              rfl
            have hchain := evalsToInTime_step hstep (hp4 (List.replicate k true))
            have hbound : (List.replicate k true).length + 1 + 1 ≤ k + 1 + 0 + 2 := by simp
            have hdec : decide (k + 1 ≤ 0) = false := by simp
            rw [hdec]
            exact evalsToInTime_mono hchain hbound
        | succ m =>
            have hstep : tm.step
                ⟨some 2, none,
                  mkH2 (true :: List.replicate k true) (true :: List.replicate m true)⟩ =
                some ⟨some 2, none, mkH2 (List.replicate k true) (List.replicate m true)⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons,
                List.tail_cons, Option.isSome_some, cond_true, update_mkH2_0, update_mkH2_1]
              rfl
            have hchain := evalsToInTime_step hstep (ih m)
            have hbound : k + m + 2 + 1 ≤ k + 1 + (m + 1) + 2 := by omega
            have hdec : decide (k ≤ m) = decide (k + 1 ≤ m + 1) := by simp
            rw [hdec] at hchain
            exact evalsToInTime_mono hchain hbound
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      rcases p with ⟨r, m, k⟩
      have hlen :
          (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc) (r, m, k)).length =
          3 + (2 * m + 1 + k) := by
        simp [pairEnc, unaryEnc, length_delimit]; rfl
      cases r with
      | false =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc) (false, m, k))) =
              ⟨some 0, none,
                mkH2 (true :: false :: false ::
                  (delimit (List.replicate m true) ++ List.replicate k true)) []⟩ := by
            change initList tm (List.map id _) = _
            rw [List.map_id]; unfold initList; congr 1; funext j; fin_cases j <;> rfl
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (decide (k ≤ m) && false))) =
              ⟨none, none, mkH2 [false] []⟩ := by
            change haltList tm (List.map id [decide (k ≤ m) && false]) = _
            simp only [Bool.and_false, List.map_id]
            unfold haltList; congr 1; funext j; fin_cases j <;> rfl
          have h0 : tm.step
              ⟨some 0, none,
                mkH2 (true :: false :: false ::
                  (delimit (List.replicate m true) ++ List.replicate k true)) []⟩ =
              some ⟨some 4, none,
                mkH2 (delimit (List.replicate m true) ++ List.replicate k true) []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
              update_mkH2_0]
            rfl
          have hchain := evalsToInTime_step h0
            (hp4 (delimit (List.replicate m true) ++ List.replicate k true))
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (delimit (List.replicate m true) ++ List.replicate k true).length + 1 + 1 ≤
                (Polynomial.X + Polynomial.C 4).eval
                  (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc)
                    (false, m, k)).length := by
            rw [hlen]; simp [length_delimit]; omega
          exact evalsToInTime_mono hchain hbound
      | true =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc) (true, m, k))) =
              ⟨some 0, none,
                mkH2 (true :: true :: false ::
                  (delimit (List.replicate m true) ++ List.replicate k true)) []⟩ := by
            change initList tm (List.map id _) = _
            rw [List.map_id]; unfold initList; congr 1; funext j; fin_cases j <;> rfl
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (decide (k ≤ m) && true))) =
              ⟨none, none, mkH2 [decide (k ≤ m)] []⟩ := by
            change haltList tm (List.map id [decide (k ≤ m) && true]) = _
            simp only [Bool.and_true, List.map_id]
            unfold haltList; congr 1; funext j; fin_cases j <;> rfl
          have h0 : tm.step
              ⟨some 0, none,
                mkH2 (true :: true :: false ::
                  (delimit (List.replicate m true) ++ List.replicate k true)) []⟩ =
              some ⟨some 1, none,
                mkH2 (delimit (List.replicate m true) ++ List.replicate k true) []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, update_mkH2_0]
            rfl
          have h1 := hp1 m 0 (List.replicate k true)
          simp only [Nat.add_zero, List.replicate_zero] at h1
          have h2 := hp2 k m
          have hchain := evalsToInTime_step h0 (h1.trans _ _ _ _ _ _ h2)
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (k + m + 2) + (m + 1) + 1 ≤
                (Polynomial.X + Polynomial.C 4).eval
                  (pairEnc (bitEncode : Bool → List Bool) (pairEnc unaryEnc unaryEnc)
                    (true, m, k)).length := by
            rw [hlen]; simp; omega
          exact evalsToInTime_mono hchain hbound }⟩

end UPClosureMachines

section DisjointPairCombinators

/-- Conditional selection `(tag, (a, b)) ↦ if tag then a else b`. -/
private theorem tm2_selectBool {α : Type} {e : α → List Bool} :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e)) e
      (fun p : Bool × α × α => if p.1 then p.2.1 else p.2.2)) := by
  let tm : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ _ => none)
              (.pop 0 (fun _ o => o)
                (.pop 0 (fun v _ => v)
                  (.branch (fun v => v == some true)
                    (.load (fun _ => none) (.goto fun _ => 1))
                    (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 1))))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 2))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 3)))
                (.load (fun _ => none) .halt))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.load (fun _ => none) (.goto fun _ => 4)))
                (.load (fun _ => none) .halt)) }
  have hp1 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 (delimit u ++ rest) acc⟩
        (some ⟨some 2, none, mkH2 rest (u.reverse ++ acc)⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 1, none, mkH2 (delimit [] ++ rest) acc⟩ =
            some ⟨some 2, none, mkH2 rest acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH2, List.head?_cons, List.tail_cons, update_mkH2_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest acc
        have hstep : tm.step ⟨some 1, none, mkH2 (delimit (b :: t) ++ rest) acc⟩ =
            some ⟨some 1, none, mkH2 (delimit t ++ rest) (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH2,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH2_0, update_mkH2_1]
          rfl
        have hrest := ih rest (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (v s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH2 v s1⟩
        (some ⟨some 3, none, mkH2 [] s1⟩)
        (v.length + 1) := by
    intro v
    induction v with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 2, none, mkH2 [] s1⟩ =
            some ⟨some 3, none, mkH2 [] s1⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s1
        have hstep : tm.step ⟨some 2, none, mkH2 (b :: t) s1⟩ =
            some ⟨some 2, none, mkH2 t s1⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (ih s1)
  have hp3 : ∀ (r s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH2 s0 r⟩
        (some ⟨none, none, mkH2 (r.reverse ++ s0) []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 3, none, mkH2 s0 []⟩ =
            some ⟨none, none, mkH2 s0 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0
        have hstep : tm.step ⟨some 3, none, mkH2 s0 (b :: t)⟩ =
            some ⟨some 3, none, mkH2 (b :: s0) t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH2_1, update_mkH2_0]
          rfl
        have hrest := ih (b :: s0)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp4 : ∀ (u rest : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH2 (delimit u ++ rest) []⟩
        (some ⟨none, none, mkH2 rest []⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some 4, none, mkH2 (delimit [] ++ rest) []⟩ =
            some ⟨none, none, mkH2 rest []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH2, List.head?_cons, List.tail_cons, update_mkH2_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest
        have hstep : tm.step ⟨some 4, none, mkH2 (delimit (b :: t) ++ rest) []⟩ =
            some ⟨some 4, none, mkH2 (delimit t ++ rest) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH2,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      rcases p with ⟨tag, a, b⟩
      set u := e a
      set v := e b
      have hlen : (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e) (tag, a, b)).length =
          3 + (2 * u.length + 1 + v.length) := by
        simp [pairEnc, length_delimit, u, v]; rfl
      cases tag with
      | true =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e) (true, a, b))) =
              ⟨some 0, none, mkH2 (true :: true :: false :: (delimit u ++ v)) []⟩ := by
            change initList tm (List.map id (true :: true :: false :: (delimit u ++ v))) = _
            rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (e a)) =
              ⟨none, none, mkH2 u []⟩ := by
            change haltList tm (List.map id u) = _
            rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have h0 : tm.step ⟨some 0, none, mkH2 (true :: true :: false :: (delimit u ++ v)) []⟩ =
              some ⟨some 1, none, mkH2 (delimit u ++ v) []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, update_mkH2_0]
            rfl
          have h1 := hp1 u v []
          simp only [List.append_nil] at h1
          have h2 := hp2 v u.reverse
          have h3 := hp3 u.reverse []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
          have hchain := evalsToInTime_step h0 ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3)
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (u.length + 1) + ((v.length + 1) + (u.length + 1)) + 1 ≤
                (Polynomial.X + Polynomial.C 4).eval
                  (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e) (true, a, b)).length := by
            rw [hlen]; simp; omega
          exact evalsToInTime_mono hchain hbound
      | false =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e) (false, a, b))) =
              ⟨some 0, none, mkH2 (true :: false :: false :: (delimit u ++ v)) []⟩ := by
            change initList tm (List.map id (true :: false :: false :: (delimit u ++ v))) = _
            rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (e b)) =
              ⟨none, none, mkH2 v []⟩ := by
            change haltList tm (List.map id v) = _
            rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have h0 : tm.step ⟨some 0, none, mkH2 (true :: false :: false :: (delimit u ++ v)) []⟩ =
              some ⟨some 4, none, mkH2 (delimit u ++ v) []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
              update_mkH2_0]
            rfl
          have h4 := hp4 u v
          have hchain := evalsToInTime_step h0 h4
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (u.length + 1) + 1 ≤
                (Polynomial.X + Polynomial.C 4).eval
                  (pairEnc (bitEncode : Bool → List Bool) (pairEnc e e) (false, a, b)).length := by
            rw [hlen]; simp; omega
          exact evalsToInTime_mono hchain hbound }⟩


/-- Generic right-reassociation of pairs: `((a, b), c) ↦ (a, (b, c))`. -/
private theorem tm2_assocR {α β γ : Type}
    {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool} :
    Nonempty (TM2ComputableInPolyTime (pairEnc (pairEnc eα eβ) eγ) (pairEnc eα (pairEnc eβ eγ))
      (fun p : (α × β) × γ => (p.1.1, (p.1.2, p.2)))) := by
  let tm : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 1)))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 2 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 2))))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 3 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 3)))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 4))))
        | 4 =>
            .pop 3 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 4))))
                (.push 0 (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => 5))))
        | 5 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun v => v.getD false)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 5))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (s rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH4 (delimit s ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkH4 rest (s.reverse ++ acc) [] []⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH4 (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkH4 rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH4, List.head?_cons, List.tail_cons, update_mkH4_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH4 (delimit (b :: t) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkH4 (delimit t ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH4,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH4_0, update_mkH4_1]
          rfl
        have hrest := ih rest (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (r s0 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH4 s0 r acc []⟩
        (some ⟨some 2, none, mkH4 s0 [] (r.reverse ++ acc) []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0 acc
        have hstep : tm.step ⟨some 1, none, mkH4 s0 [] acc []⟩ =
            some ⟨some 2, none, mkH4 s0 [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 acc
        have hstep : tm.step ⟨some 1, none, mkH4 s0 (b :: t) acc []⟩ =
            some ⟨some 1, none, mkH4 s0 t (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH4_1, update_mkH4_2]
          rfl
        have hrest := ih s0 (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (u rest s0 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH4 s0 acc (delimit u ++ rest) []⟩
        (some ⟨some 3, none, mkH4 s0 (u.reverse ++ acc) rest []⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest s0 acc
        have hstep : tm.step ⟨some 2, none, mkH4 s0 acc (delimit [] ++ rest) []⟩ =
            some ⟨some 3, none, mkH4 s0 acc rest []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH4, List.head?_cons, List.tail_cons, update_mkH4_2]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest s0 acc
        have hstep : tm.step ⟨some 2, none, mkH4 s0 acc (delimit (b :: t) ++ rest) []⟩ =
            some ⟨some 2, none, mkH4 s0 (b :: acc) (delimit t ++ rest) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH4,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH4_2, update_mkH4_1]
          rfl
        have hrest := ih rest s0 (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp3 : ∀ (v s0 s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH4 s0 s1 v acc⟩
        (some ⟨some 4, none, mkH4 (false :: s0) s1 [] (v.reverse ++ acc)⟩)
        (v.length + 1) := by
    intro v
    induction v with
    | nil =>
        intro s0 s1 acc
        have hstep : tm.step ⟨some 3, none, mkH4 s0 s1 [] acc⟩ =
            some ⟨some 4, none, mkH4 (false :: s0) s1 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_2, update_mkH4_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 s1 acc
        have hstep : tm.step ⟨some 3, none, mkH4 s0 s1 (b :: t) acc⟩ =
            some ⟨some 3, none, mkH4 s0 s1 t (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH4_2, update_mkH4_3]
          rfl
        have hrest := ih s0 s1 (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp4 : ∀ (r s0 s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH4 s0 s1 [] r⟩
        (some ⟨some 5, none, mkH4 (false :: ((r.reverse.flatMap fun x => [true, x]) ++ s0)) s1 [] []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0 s1
        have hstep : tm.step ⟨some 4, none, mkH4 s0 s1 [] []⟩ =
            some ⟨some 5, none, mkH4 (false :: s0) s1 [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_3, update_mkH4_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.flatMap_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 s1
        have hstep : tm.step ⟨some 4, none, mkH4 s0 s1 [] (b :: t)⟩ =
            some ⟨some 4, none, mkH4 (true :: b :: s0) s1 [] t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH4_3, update_mkH4_0]
          rfl
        have hrest := ih (true :: b :: s0) s1
        rw [flatMap_delimit_reverse_cons] at hrest
        exact evalsToInTime_step hstep hrest
  have hp5 : ∀ (r s0 : List Bool),
      EvalsToInTime tm.step
        ⟨some 5, none, mkH4 s0 r [] []⟩
        (some ⟨none, none, mkH4 ((r.reverse.flatMap fun x => [true, x]) ++ s0) [] [] []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0
        have hstep : tm.step ⟨some 5, none, mkH4 s0 [] [] []⟩ =
            some ⟨none, none, mkH4 s0 [] [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH4_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.flatMap_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0
        have hstep : tm.step ⟨some 5, none, mkH4 s0 (b :: t) [] []⟩ =
            some ⟨some 5, none, mkH4 (true :: b :: s0) t [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH4, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH4_1, update_mkH4_0]
          rfl
        have hrest := ih (true :: b :: s0)
        rw [flatMap_delimit_reverse_cons] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 8
    outputsFun := fun p => by
      rcases p with ⟨⟨a, b⟩, c⟩
      set u := eα a
      set v := eβ b
      set w := eγ c
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun
            (pairEnc (pairEnc eα eβ) eγ ((a, b), c))) =
          ⟨some 0, none, mkH4 (delimit (delimit u ++ v) ++ w) [] [] []⟩ := by
        change initList tm (List.map id (delimit (delimit u ++ v) ++ w)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (pairEnc eα (pairEnc eβ eγ) (a, (b, c)))) =
          ⟨none, none, mkH4 (delimit u ++ (delimit v ++ w)) [] [] []⟩ := by
        change haltList tm (List.map id (delimit u ++ (delimit v ++ w))) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 (delimit u ++ v) w []
      simp only [List.append_nil] at h1
      have h2 := hp1 (delimit u ++ v).reverse w []
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have h3 := hp2 u v w []
      simp only [List.append_nil] at h3
      have h4 := hp3 v w u.reverse []
      simp only [List.append_nil] at h4
      have h5 := hp4 v.reverse (false :: w) u.reverse
      simp only [List.reverse_reverse, List.length_reverse, flatMap_delimit_append_false] at h5
      have h6 := hp5 u.reverse (false :: (delimit v ++ w))
      simp only [List.reverse_reverse, List.length_reverse, flatMap_delimit_append_false] at h6
      have hchain :=
        ((((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans _ _ _ _ _ _ h4).trans
          _ _ _ _ _ _ h5).trans _ _ _ _ _ _ h6
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc (pairEnc eα eβ) eγ ((a, b), c)).length =
          2 * (2 * u.length + 1 + v.length) + 1 + w.length := by
        simp [pairEnc, length_delimit, u, v, w]
      have hbound :
          (u.length + 1) + ((v.length + 1) + ((v.length + 1) + ((u.length + 1) +
            (((delimit u ++ v).length + 1) + ((delimit u ++ v).length + 1))))) ≤
            (Polynomial.C 2 * Polynomial.X + Polynomial.C 8).eval
              (pairEnc (pairEnc eα eβ) eγ ((a, b), c)).length := by
        rw [hlen, List.length_append, length_delimit]
        simp
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Adding a polynomial witness-length guard preserves `IsPolyTime`. -/
private lemma isPolyTime_lengthGuard (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) :
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && R xw) := by
  have h1 := tm2_dup (eα := pairEnc (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool))
  have h2 := tm2_comp_nonempty h1
    (tm2_mapSnd_nonempty (eα := pairEnc (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool)) hR)
  have h3 := tm2_comp_nonempty h2
    (tm2_swapPair (eα := pairEnc (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool))
      (eβ := (bitEncode : Bool → List Bool)))
  have h4 := tm2_comp_nonempty h3
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_mapSnd_nonempty (eα := (bitEncode : List Bool → List Bool)) tm2_listLenUnary))
  have h5 := tm2_comp_nonempty h4
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_mapFst_nonempty (eβ := unaryEnc)
        (tm2_comp_nonempty tm2_listLenUnary (unary_eval_poly p))))
  have h6 := tm2_comp_nonempty h5 tm2_checkLeAndBool
  have hfun :
      ((fun t : Bool × ℕ × ℕ => decide (t.2.2 ≤ t.2.1) && t.1) ∘
        (fun t : Bool × List Bool × ℕ => (t.1, ((fun n => p.eval n) ∘ List.length) t.2.1, t.2.2)) ∘
        (fun t : Bool × List Bool × List Bool => (t.1, t.2.1, t.2.2.length)) ∘
        Prod.swap ∘
        (fun t : (List Bool × List Bool) × (List Bool × List Bool) => (t.1, R t.2)) ∘
        (fun xw : List Bool × List Bool => (xw, xw))) =
      (fun xw : List Bool × List Bool => decide (xw.2.length ≤ p.eval xw.1.length) && R xw) := by
    funext ⟨x, w⟩
    rfl
  rw [hfun] at h6
  exact h6


private def splitHead3 : List Bool → Bool × Bool × List Bool
  | [] => (false, false, [])
  | b :: t => (true, b, t)

/-- Split a bitstring into `(isNonempty, headBit, tail)`. -/
private theorem tm2_splitHead3 :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (pairEnc (bitEncode : Bool → List Bool)
        (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool)))
      splitHead3) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun () =>
        .peek () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push () (fun _ => false)
              (.push () (fun _ => true)
                (.push () (fun _ => true)
                  (.load (fun _ => none) .halt))))
            (.push () (fun _ => false)
              (.push () (fun _ => false)
                (.push () (fun _ => true)
                  (.push () (fun _ => false)
                    (.push () (fun _ => false)
                      (.push () (fun _ => true)
                        (.load (fun _ => none) .halt)))))))) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun z => by
      cases z with
      | nil =>
          have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode ([] : List Bool)))) =
              some (haltList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool)
                  (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool))
                  (splitHead3 [])))) := by
            change tm.step (initList tm (List.map id [])) =
              some (haltList tm (List.map id [true, false, false, true, false, false]))
            rw [List.map_id, List.map_id]
            simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
            rfl
          have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode ([] : List Bool)).length := by simp
          exact evalsToInTime_mono h hbound
      | cons b t =>
          have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (b :: t)))) =
              some (haltList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool)
                  (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool))
                  (splitHead3 (b :: t))))) := by
            change tm.step (initList tm (List.map id (true :: b :: false :: bitEncode t))) =
              some (haltList tm (List.map id
                (true :: true :: false :: true :: b :: false :: bitEncode t)))
            rw [List.map_id, List.map_id]
            simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
            rfl
          have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode (b :: t)).length := by simp
          exact evalsToInTime_mono h hbound }⟩

/-- Any binary Boolean operation `(a, b) ↦ op a b` is computable in constant time. -/
private theorem tm2_boolOp (op : Bool → Bool → Bool) :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (bitEncode : Bool → List Bool) (bitEncode : Bool → List Bool))
      (bitEncode : Bool → List Bool)
      (fun p : Bool × Bool => op p.1 p.2)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun () =>
        .pop () (fun _ _ => none)
          (.pop () (fun _ o => o)
            (.pop () (fun s _ => s)
              (.pop () (fun s o => some (op (s.getD false) (o.getD false)))
                (.push () (fun s => s.getD false)
                  (.load (fun _ => none) .halt))))) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun
            (pairEnc (bitEncode : Bool → List Bool) (bitEncode : Bool → List Bool) (a, b)))) =
          some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (op a b)))) := by
        change tm.step (initList tm (List.map id [true, a, false, b])) =
          some (haltList tm (List.map id [op a b]))
        rw [List.map_id, List.map_id]
        simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
        rfl
      have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hbound : 1 ≤ (Polynomial.C 1).eval
          (pairEnc (bitEncode : Bool → List Bool) (bitEncode : Bool → List Bool) (a, b)).length := by
        simp
      exact evalsToInTime_mono h hbound }⟩

/-- Prepend `false` to a bitstring: `x ↦ false :: x`. -/
private theorem tm2_consFalse :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) bitEncode
      (fun x : List Bool => false :: x)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Unit
      initialState := ()
      m := fun () =>
        .push () (fun _ => false)
          (.push () (fun _ => false)
            (.push () (fun _ => true) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun x => by
      have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
          some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (false :: x)))) := by
        change tm.step (initList tm (List.map id (bitEncode x))) =
          some (haltList tm (List.map id (true :: false :: false :: bitEncode x)))
        rw [List.map_id, List.map_id]
        simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
        rfl
      have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode x).length := by simp
      exact evalsToInTime_mono h hbound }⟩

private def flipHead : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: t

/-- Toggle the head bit of a nonempty bitstring (`[] ↦ []`, `b :: t ↦ (!b) :: t`). -/
private theorem tm2_flipHead :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) bitEncode flipHead) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun () =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.pop () (fun _ o => o)
              (.push () (fun v => !(v.getD false))
                (.push () (fun _ => true)
                  (.load (fun _ => none) .halt))))
            (.load (fun _ => none) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun z => by
      cases z with
      | nil =>
          have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode ([] : List Bool)))) =
              some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (flipHead [])))) := by
            change tm.step (initList tm (List.map id [])) =
              some (haltList tm (List.map id []))
            rw [List.map_id]
            simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
            rfl
          have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode ([] : List Bool)).length := by simp
          exact evalsToInTime_mono h hbound
      | cons b t =>
          have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (b :: t)))) =
              some (haltList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (flipHead (b :: t))))) := by
            change tm.step (initList tm (List.map id (true :: b :: false :: bitEncode t))) =
              some (haltList tm (List.map id (true :: (!b) :: false :: bitEncode t)))
            rw [List.map_id, List.map_id]
            simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
            rfl
          have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode (b :: t)).length := by simp
          exact evalsToInTime_mono h hbound }⟩

/-- Tagged verifier combining `RA'` (for `false :: x`), `RB'` (for `true :: x`), and default
Boolean `d` (for `[]`). -/
private lemma isPolyTime_taggedVerifier (op : Bool → Bool → Bool)
    {RA' RB' : List Bool × List Bool → Bool}
    (hRA' : IsPolyTime RA') (hRB' : IsPolyTime RB') :
    IsPolyTime (fun zw : List Bool × List Bool =>
      let t := splitHead3 zw.1
      op t.1 (if t.2.1 then RB' (t.2.2, zw.2) else RA' (t.2.2, zw.2))) := by
  have h1 := tm2_mapFst_nonempty (eβ := (bitEncode : List Bool → List Bool)) tm2_splitHead3
  have h2 := tm2_comp_nonempty h1
    (tm2_assocR (eα := (bitEncode : Bool → List Bool))
      (eβ := pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool))
      (eγ := (bitEncode : List Bool → List Bool)))
  have h3 := tm2_comp_nonempty h2
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_assocR (eα := (bitEncode : Bool → List Bool))
        (eβ := (bitEncode : List Bool → List Bool))
        (eγ := (bitEncode : List Bool → List Bool))))
  have h4 := tm2_comp_nonempty h3
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_dup (eα := pairEnc (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool)))))
  have h5 := tm2_comp_nonempty h4
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapFst_nonempty
          (eβ := pairEnc (bitEncode : List Bool → List Bool) (bitEncode : List Bool → List Bool)) hRB')))
  have h6 := tm2_comp_nonempty h5
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool)) hRA')))
  have h7 := tm2_comp_nonempty h6
    (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
      (tm2_selectBool (e := (bitEncode : Bool → List Bool))))
  have h8 := tm2_comp_nonempty h7 (tm2_boolOp op)
  have hfun :
      ((fun p : Bool × Bool => op p.1 p.2) ∘
        (fun p : Bool × Bool × Bool × Bool => (p.1, if p.2.1 then p.2.2.1 else p.2.2.2)) ∘
        (fun p : Bool × Bool × Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2.1, RA' p.2.2.2)) ∘
        (fun p : Bool × Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
          (p.1, p.2.1, RB' p.2.2.1, p.2.2.2)) ∘
        (fun p : Bool × Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2, p.2.2)) ∘
        (fun p : Bool × (Bool × List Bool) × List Bool => (p.1, p.2.1.1, p.2.1.2, p.2.2)) ∘
        (fun p : (Bool × Bool × List Bool) × List Bool => (p.1.1, p.1.2, p.2)) ∘
        (fun zw : List Bool × List Bool => (splitHead3 zw.1, zw.2))) =
      (fun zw : List Bool × List Bool =>
        let t := splitHead3 zw.1
        op t.1 (if t.2.1 then RB' (t.2.2, zw.2) else RA' (t.2.2, zw.2))) := by
    funext ⟨z, w⟩
    rfl
  rw [hfun] at h8
  exact h8

private def symA (A B : DecisionProblem) : DecisionProblem
  | [] => false
  | false :: x => A x
  | true :: x => B x

private lemma pairReducible_trans {A₁ B₁ A₂ B₂ A₃ B₃ : DecisionProblem}
    (h12 : PairReducible A₁ B₁ A₂ B₂) (h23 : PairReducible A₂ B₂ A₃ B₃) :
    PairReducible A₁ B₁ A₃ B₃ := by
  obtain ⟨f, hf_poly, hfA, hfB⟩ := h12
  obtain ⟨g, hg_poly, hgA, hgB⟩ := h23
  exact ⟨g ∘ f, tm2_comp_nonempty hf_poly hg_poly,
    fun x hx => hgA (f x) (hfA x hx),
    fun x hx => hgB (f x) (hfB x hx)⟩

private lemma pairReducible_to_sym (A B : DecisionProblem) :
    PairReducible A B (symA A B) (symA B A) :=
  ⟨fun x => false :: x, tm2_consFalse, fun _ h => h, fun _ h => h⟩

private lemma pairReducible_sym_selfDual (A B : DecisionProblem) :
    PairReducible (symA B A) (symA A B) (symA A B) (symA B A) := by
  refine ⟨flipHead, tm2_flipHead, ?_, ?_⟩
  · intro z hz
    cases z with
    | nil => cases hz
    | cons b x => cases b <;> simpa [symA, flipHead] using hz
  · intro z hz
    cases z with
    | nil => cases hz
    | cons b x => cases b <;> simpa [symA, flipHead] using hz

end DisjointPairCombinators

section MainProof

private lemma symA_mem_NP {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) :
    symA A B ∈ NP := by
  obtain ⟨pA, RA, hRA_poly, hA_iff⟩ := hA
  obtain ⟨pB, RB, hRB_poly, hB_iff⟩ := hB
  let RA' : List Bool × List Bool → Bool := fun xw =>
    decide (xw.2.length ≤ pA.eval xw.1.length) && RA xw
  let RB' : List Bool × List Bool → Bool := fun xw =>
    decide (xw.2.length ≤ pB.eval xw.1.length) && RB xw
  have hRA'_poly : IsPolyTime RA' := isPolyTime_lengthGuard pA hRA_poly
  have hRB'_poly : IsPolyTime RB' := isPolyTime_lengthGuard pB hRB_poly
  let R : List Bool × List Bool → Bool := fun zw =>
    let t := splitHead3 zw.1
    t.1 && (if t.2.1 then RB' (t.2.2, zw.2) else RA' (t.2.2, zw.2))
  have hR_poly : IsPolyTime R := isPolyTime_taggedVerifier (fun a b => a && b) hRA'_poly hRB'_poly
  refine ⟨pA + pB, R, hR_poly, ?_⟩
  intro z
  cases z with
  | nil =>
      simp [symA, R, splitHead3]
  | cons b x =>
      cases b with
      | false =>
          simp only [symA, R, splitHead3, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            List.length_cons, Polynomial.eval_add]
          rw [hA_iff x]
          constructor
          · rintro ⟨w, hwlen, hwR⟩
            refine ⟨w, ?_, ?_⟩
            · have hmono := poly_eval_mono pA (Nat.le_add_right x.length 1)
              omega
            · simp [RA', hwlen, hwR]
          · rintro ⟨w, _, hwR'⟩
            simp only [RA', Bool.and_eq_true, decide_eq_true_eq] at hwR'
            exact ⟨w, hwR'.1, hwR'.2⟩
      | true =>
          simp only [symA, R, splitHead3, ↓reduceIte, Bool.true_and,
            List.length_cons, Polynomial.eval_add]
          rw [hB_iff x]
          constructor
          · rintro ⟨w, hwlen, hwR⟩
            refine ⟨w, ?_, ?_⟩
            · have hmono := poly_eval_mono pB (Nat.le_add_right x.length 1)
              omega
            · simp [RB', hwlen, hwR]
          · rintro ⟨w, _, hwR'⟩
            simp only [RB', Bool.and_eq_true, decide_eq_true_eq] at hwR'
            exact ⟨w, hwR'.1, hwR'.2⟩

private theorem main_proof :
    OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_R1.H1 := by
  rintro ⟨A, B, ⟨⟨hA_NP, hB_NP, hAB_disj⟩, hAB_hard⟩⟩
  refine ⟨symA A B, symA B A, ⟨⟨symA_mem_NP hA_NP hB_NP, symA_mem_NP hB_NP hA_NP, ?_⟩, ?_⟩,
    pairReducible_sym_selfDual A B⟩
  · intro z ⟨h1, h2⟩
    cases z with
    | nil => cases h1
    | cons b x =>
        cases b with
        | false => exact hAB_disj x ⟨h1, h2⟩
        | true => exact hAB_disj x ⟨h2, h1⟩
  · intro A' B' hA'B'
    exact pairReducible_trans (hAB_hard A' B' hA'B') (pairReducible_to_sym A B)

end MainProof

end OMA.DisjointNPSymmetrization

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_R1.H1 :=
  OMA.DisjointNPSymmetrization.main_proof
