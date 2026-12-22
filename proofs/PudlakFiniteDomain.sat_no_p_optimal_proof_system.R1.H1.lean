import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1

/-!
# Proof of `PudlakFiniteDomain.sat_no_p_optimal_proof_system.R1.H1`

Köbler–Messner–Torán (2003) [KMT03] many-one downward invariance of p-optimal proof
systems: if `L₂ ≤_m^p L₁`, `L₂` is nonempty, and `L₁` admits a p-optimal proof system `P`,
then `L₂` also admits a p-optimal proof system `P'`.
-/

namespace OMA.KMT03Invariance

open ComplexityTheory BitstringEncoding Turing Computability StateTransition PudlakFiniteDomain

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

private def mkH2 (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool
  | 0 => s0
  | 1 => s1

private lemma update_mkH2_0 (s0 s0' s1 : List Bool) :
    Function.update (mkH2 s0 s1) 0 s0' = mkH2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkH2_1 (s0 s1 s1' : List Bool) :
    Function.update (mkH2 s0 s1) 1 s1' = mkH2 s0 s1' := by
  funext k; fin_cases k <;> rfl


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

section KMT03Machines

/-- Prepend `true` to a bitstring: `π ↦ true :: π`. -/
private theorem tm2_consTrue :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) bitEncode
      (fun π : List Bool => true :: π)) := by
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
          (.push () (fun _ => true)
            (.push () (fun _ => true) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun π => by
      have hstep : tm.step (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode π))) =
          some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (true :: π)))) := by
        change tm.step (initList tm (List.map id (bitEncode π))) =
          some (haltList tm (List.map id (true :: true :: false :: bitEncode π)))
        rw [List.map_id, List.map_id]
        simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
        rfl
      have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode π).length := by simp
      exact evalsToInTime_mono h hbound }⟩

/-- Delimit-concatenate a pair of bitstrings: `(a, b) ↦ delimit a ++ b`. -/
private theorem tm2_delimitConcat :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (bitEncode : List Bool → List Bool) bitEncode) bitEncode
      (fun p : List Bool × List Bool => delimit p.1 ++ p.2)) := by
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
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ _ => none)
                  (.pop 0 (fun _ _ => none)
                    (.pop 0 (fun _ o => o)
                      (.push 1 (fun v => v.getD false)
                        (.pop 0 (fun _ _ => none)
                          (.pop 0 (fun _ _ => none)
                            (.load (fun _ => none) (.goto fun _ => 0))))))))
                (.push 0 (fun _ => false)
                  (.push 0 (fun _ => false)
                    (.push 0 (fun _ => true)
                      (.load (fun _ => none) (.goto fun _ => 1))))))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => false)
                  (.push 0 (fun v => v.getD false)
                    (.push 0 (fun _ => true)
                      (.push 0 (fun _ => false)
                        (.push 0 (fun _ => true)
                          (.push 0 (fun _ => true)
                            (.load (fun _ => none) (.goto fun _ => 1))))))))
                (.load (fun _ => none) .halt)) }
  have hp0 : ∀ (a rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (delimit (bitEncode a) ++ rest) acc⟩
        (some ⟨some 1, none, mkH2 (true :: false :: false :: rest) (a.reverse ++ acc)⟩)
        (a.length + 1) := by
    intro a
    induction a with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit (bitEncode ([] : List Bool)) ++ rest) acc⟩ =
            some ⟨some 1, none, mkH2 (true :: false :: false :: rest) acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, delimit,
            List.cons_append, List.nil_append, mkH2, List.head?_cons, List.tail_cons, update_mkH2_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x t ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkH2 (delimit (bitEncode (x :: t)) ++ rest) acc⟩ =
            some ⟨some 0, none, mkH2 (delimit (bitEncode t) ++ rest) (x :: acc)⟩ := by
          rw [delimit_bitEncode_cons]
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.cons_append, mkH2,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH2_0, update_mkH2_1]
          rfl
        have hrest := ih rest (x :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (r s : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 s r⟩
        (some ⟨none, none, mkH2 (bitEncode (r.reverse.flatMap fun x => [true, x]) ++ s) []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s
        have hstep : tm.step ⟨some 1, none, mkH2 s []⟩ =
            some ⟨none, none, mkH2 s []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.flatMap_nil, bitEncode_listBool_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x t ih =>
        intro s
        have hstep : tm.step ⟨some 1, none, mkH2 s (x :: t)⟩ =
            some ⟨some 1, none, mkH2 (true :: true :: false :: true :: x :: false :: s) t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH2_1, update_mkH2_0]
          rfl
        have hrest := ih (true :: true :: false :: true :: x :: false :: s)
        have heq : bitEncode (t.reverse.flatMap fun y => [true, y]) ++
              (true :: true :: false :: true :: x :: false :: s) =
            bitEncode ((x :: t).reverse.flatMap fun y => [true, y]) ++ s := by
          rw [List.reverse_cons, List.flatMap_append, bitEncode_listBool_append, List.append_assoc]
          rfl
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      rcases p with ⟨a, b⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun
            (pairEnc (bitEncode : List Bool → List Bool) bitEncode (a, b))) =
          ⟨some 0, none, mkH2 (delimit (bitEncode a) ++ bitEncode b) []⟩ := by
        change initList tm (List.map id (delimit (bitEncode a) ++ bitEncode b)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (delimit a ++ b))) =
          ⟨none, none, mkH2 (bitEncode (delimit a ++ b)) []⟩ := by
        change haltList tm (List.map id (bitEncode (delimit a ++ b))) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have h1 := hp0 a (bitEncode b) []
      simp only [List.append_nil] at h1
      have h2 := hp1 a.reverse (true :: false :: false :: bitEncode b)
      simp only [List.reverse_reverse, List.length_reverse] at h2
      have hcomb : bitEncode (a.flatMap fun x => [true, x]) ++
            (true :: false :: false :: bitEncode b) =
          bitEncode (delimit a ++ b) := by
        have hs : true :: false :: false :: bitEncode b = bitEncode (delimit [] ++ b) := rfl
        rw [hs, ← bitEncode_listBool_append, ← List.append_assoc, ← delimit_append, List.append_nil]
      rw [hcomb] at h2
      have hchain := h1.trans _ _ _ _ _ _ h2
      rw [← hinit, ← hhalt] at hchain
      have hlen : (pairEnc (bitEncode : List Bool → List Bool) bitEncode (a, b)).length =
          2 * (3 * a.length) + 1 + 3 * b.length := by
        simp [pairEnc, length_delimit, bitEncode_listBool_length]
      have hbound : (a.length + 1) + (a.length + 1) ≤
          (Polynomial.X + Polynomial.C 2).eval
            (pairEnc (bitEncode : List Bool → List Bool) bitEncode (a, b)).length := by
        rw [hlen]; simp; omega
      exact evalsToInTime_mono hchain hbound }⟩

private def splitHead : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: t => (b, t)

/-- Split the head bit of a list (defaulting `[]` to `(false, [])`). -/
private theorem tm2_splitHead :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool)) splitHead) := by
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
            (.load (fun _ => none) .halt)
            (.push () (fun _ => false)
              (.push () (fun _ => false)
                (.push () (fun _ => true)
                  (.load (fun _ => none) .halt))))) }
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
                (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool)
                  (splitHead [])))) := by
            change tm.step (initList tm (List.map id [])) =
              some (haltList tm (List.map id [true, false, false]))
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
                (pairEnc (bitEncode : Bool → List Bool) (bitEncode : List Bool → List Bool)
                  (splitHead (b :: t))))) := by
            change tm.step (initList tm (List.map id (true :: b :: false :: bitEncode t))) =
              some (haltList tm (List.map id (true :: b :: false :: bitEncode t)))
            rw [List.map_id]
            simp [FinTM2.step, TM2.step, tm, TM2.stepAux, initList, haltList]
            rfl
          have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          have hbound : 1 ≤ (Polynomial.C 1).eval (bitEncode (b :: t)).length := by simp
          exact evalsToInTime_mono h hbound }⟩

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

private def delimitBitEncPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimitBitEncPrefix t

private lemma delimitBitEncPrefix_append (u v : List Bool) :
    delimitBitEncPrefix (u ++ v) = delimitBitEncPrefix u ++ delimitBitEncPrefix v := by
  induction u with
  | nil => rfl
  | cons b t ih => simp [delimitBitEncPrefix, ih]

private lemma delimitBitEncPrefix_append_false (u rest : List Bool) :
    delimitBitEncPrefix u ++ (false :: rest) = delimit (bitEncode u) ++ rest := by
  induction u with
  | nil => rfl
  | cons b t ih =>
      rw [delimit_bitEncode_cons]
      simp [delimitBitEncPrefix, ih]

private def parseUndelimit (z : List Bool) : Bool × List Bool × List Bool :=
  match undelimit z with
  | none => (false, [], [])
  | some (π, y) => (true, π, y)

/-- Parse `undelimit z` directly on `bitEncode z`. -/
private theorem tm2_parseUndelimit :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (pairEnc (bitEncode : Bool → List Bool)
        (pairEnc (bitEncode : List Bool → List Bool) bitEncode))
      parseUndelimit) := by
  let tm : FinTM2 :=
    { K := Fin 2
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
                (.pop 0 (fun _ o => o)
                  (.pop 0 (fun v _ => v)
                    (.branch (fun v => v == some true)
                      (.pop 0 (fun _ o => o)
                        (.branch (fun v => v.isSome)
                          (.pop 0 (fun _ o => o)
                            (.pop 0 (fun v _ => v)
                              (.push 1 (fun v => v.getD false)
                                (.load (fun _ => none) (.goto fun _ => 0)))))
                          (.load (fun _ => none) (.goto fun _ => 2))))
                      (.push 0 (fun _ => false)
                        (.load (fun _ => none) (.goto fun _ => 1))))))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 1 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 0 (fun _ => false)
                  (.push 0 (fun _ => true)
                    (.push 0 (fun v => v.getD false)
                      (.push 0 (fun _ => true)
                        (.push 0 (fun _ => true)
                          (.push 0 (fun _ => true)
                            (.load (fun _ => none) (.goto fun _ => 1))))))))
                (.push 0 (fun _ => false)
                  (.push 0 (fun _ => true)
                    (.push 0 (fun _ => true)
                      (.load (fun _ => none) .halt)))))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 2))
                (.push 0 (fun _ => false)
                  (.push 0 (fun _ => false)
                    (.push 0 (fun _ => false)
                      (.push 0 (fun _ => true)
                        (.load (fun _ => none) .halt)))))) }
  have hp1 : ∀ (r s : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH2 s r⟩
        (some ⟨none, none, mkH2 (true :: true :: false :: delimitBitEncPrefix r.reverse ++ s) []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s
        have hstep : tm.step ⟨some 1, none, mkH2 s []⟩ =
            some ⟨none, none, mkH2 (true :: true :: false :: s) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1, update_mkH2_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, delimitBitEncPrefix, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s
        have hstep : tm.step ⟨some 1, none, mkH2 s (b :: t)⟩ =
            some ⟨some 1, none, mkH2 (true :: true :: true :: b :: true :: false :: s) t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH2_1, update_mkH2_0]
          rfl
        have hrest := ih (true :: true :: true :: b :: true :: false :: s)
        have heq :
            true :: true :: false :: delimitBitEncPrefix t.reverse ++
              (true :: true :: true :: b :: true :: false :: s) =
            true :: true :: false :: delimitBitEncPrefix (b :: t).reverse ++ s := by
          rw [List.reverse_cons, delimitBitEncPrefix_append]
          simp [delimitBitEncPrefix, List.append_assoc]
        rw [heq] at hrest
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (r : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH2 [] r⟩
        (some ⟨none, none, mkH2 [true, false, false, false] []⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        have hstep : tm.step ⟨some 2, none, mkH2 [] []⟩ =
            some ⟨none, none, mkH2 [true, false, false, false] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH2_1, update_mkH2_0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        have hstep : tm.step ⟨some 2, none, mkH2 [] (b :: t)⟩ =
            some ⟨some 2, none, mkH2 [] t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH2_1]
          rfl
        exact evalsToInTime_step hstep ih
  have hp0 : ∀ (n : ℕ) (z acc : List Bool), z.length ≤ n →
      EvalsToInTime tm.step
        ⟨some 0, none, mkH2 (bitEncode z) acc⟩
        (some ⟨none, none, mkH2
          (match undelimit z with
          | none => [true, false, false, false]
          | some (π, y) =>
              true :: true :: false :: delimit (bitEncode (acc.reverse ++ π)) ++ bitEncode y)
          []⟩)
        (z.length + acc.length + 2) := by
    intro n
    induction n with
    | zero =>
        intro z acc hlen
        have hz : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hz
        have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode ([] : List Bool)) acc⟩ =
            some ⟨some 2, none, mkH2 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, mkH2,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, update_mkH2_0]
          rfl
        have hchain := evalsToInTime_step hstep (hp2 acc)
        have hbound : acc.length + 1 + 1 ≤ ([] : List Bool).length + acc.length + 2 := by simp
        simp only [undelimit]; exact evalsToInTime_mono hchain hbound
    | succ n ih =>
        intro z acc hlen
        cases z with
        | nil =>
            have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode ([] : List Bool)) acc⟩ =
                some ⟨some 2, none, mkH2 [] acc⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, bitEncode_listBool_nil, mkH2,
                List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, update_mkH2_0]
              rfl
            have hchain := evalsToInTime_step hstep (hp2 acc)
            have hbound : acc.length + 1 + 1 ≤ ([] : List Bool).length + acc.length + 2 := by simp
            simp only [undelimit]; exact evalsToInTime_mono hchain hbound
        | cons b1 rest =>
            cases b1 with
            | false =>
                have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode (false :: rest)) acc⟩ =
                    some ⟨some 1, none, mkH2 (false :: bitEncode rest) acc⟩ := by
                  rw [bitEncode_listBool_cons]
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons,
                    List.tail_cons, Option.isSome_some, cond_true, update_mkH2_0]
                  rfl
                have hrest := hp1 acc (false :: bitEncode rest)
                have heq :
                    true :: true :: false :: delimitBitEncPrefix acc.reverse ++
                      (false :: bitEncode rest) =
                    true :: true :: false :: delimit (bitEncode (acc.reverse ++ [])) ++
                      bitEncode rest := by
                  simp only [List.append_nil, List.cons_append, delimitBitEncPrefix_append_false]
                rw [heq] at hrest
                have hchain := evalsToInTime_step hstep hrest
                have hbound : acc.length + 1 + 1 ≤ (false :: rest).length + acc.length + 2 := by
                  simp
                simp only [undelimit]; exact evalsToInTime_mono hchain hbound
            | true =>
                cases rest with
                | nil =>
                    have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode [true]) acc⟩ =
                        some ⟨some 2, none, mkH2 [] acc⟩ := by
                      rw [bitEncode_listBool_cons, bitEncode_listBool_nil]
                      simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons,
                        List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some,
                        Option.isSome_none, beq_self_eq_true, cond_true, cond_false, update_mkH2_0]
                      rfl
                    have hchain := evalsToInTime_step hstep (hp2 acc)
                    have hbound : acc.length + 1 + 1 ≤ [true].length + acc.length + 2 := by simp
                    simp only [undelimit]; exact evalsToInTime_mono hchain hbound
                | cons b2 rest' =>
                    have hstep : tm.step ⟨some 0, none, mkH2 (bitEncode (true :: b2 :: rest')) acc⟩ =
                        some ⟨some 0, none, mkH2 (bitEncode rest') (b2 :: acc)⟩ := by
                      rw [bitEncode_listBool_cons, bitEncode_listBool_cons]
                      simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH2, List.head?_cons,
                        List.tail_cons, Option.isSome_some, beq_self_eq_true, cond_true,
                        Option.getD_some, update_mkH2_0, update_mkH2_1]
                      rfl
                    have hlen' : rest'.length ≤ n := by
                      simp only [List.length_cons] at hlen; omega
                    have hrest := ih rest' (b2 :: acc) hlen'
                    have hchain := evalsToInTime_step hstep hrest
                    have hbound :
                        rest'.length + (b2 :: acc).length + 2 + 1 ≤
                          (true :: b2 :: rest').length + acc.length + 2 := by
                      simp; omega
                    have hmatch :
                        (match undelimit rest' with
                        | none => [true, false, false, false]
                        | some (π, y) =>
                            true :: true :: false ::
                              delimit (bitEncode ((b2 :: acc).reverse ++ π)) ++ bitEncode y) =
                        (match undelimit (true :: b2 :: rest') with
                        | none => [true, false, false, false]
                        | some (π, y) =>
                            true :: true :: false ::
                              delimit (bitEncode (acc.reverse ++ π)) ++ bitEncode y) := by
                      simp only [undelimit]
                      cases undelimit rest' with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨π, y⟩
                          simp [List.reverse_cons, List.append_assoc]
                    rw [hmatch] at hchain
                    exact evalsToInTime_mono hchain hbound
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun z => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
          ⟨some 0, none, mkH2 (bitEncode z) []⟩ := by
        change initList tm (List.map id (bitEncode z)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hrun := hp0 z.length z [] le_rfl
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hrun
      have hout :
          (match undelimit z with
          | none => [true, false, false, false]
          | some (π, y) => true :: true :: false :: delimit (bitEncode π) ++ bitEncode y) =
          pairEnc (bitEncode : Bool → List Bool)
            (pairEnc (bitEncode : List Bool → List Bool) bitEncode) (parseUndelimit z) := by
        unfold parseUndelimit
        cases undelimit z with
        | none => rfl
        | some p => rfl
      rw [hout] at hrun
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (pairEnc (bitEncode : Bool → List Bool)
              (pairEnc (bitEncode : List Bool → List Bool) bitEncode) (parseUndelimit z))) =
          ⟨none, none, mkH2 (pairEnc (bitEncode : Bool → List Bool)
            (pairEnc (bitEncode : List Bool → List Bool) bitEncode) (parseUndelimit z)) []⟩ := by
        change haltList tm (List.map id _) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      rw [← hinit, ← hhalt] at hrun
      have hbound : z.length + 2 ≤ (Polynomial.X + Polynomial.C 2).eval (bitEncode z).length := by
        rw [bitEncode_listBool_length]; simp; omega
      exact evalsToInTime_mono hrun hbound }⟩

/-- Check `ok ∧ (u = v)` on `(ok, (u, (v, y)))` and output `if ok && (u == v) then y else y₀`. -/
private theorem tm2_checkEqAndSelect (y₀ : List Bool) :
    Nonempty (TM2ComputableInPolyTime
      (pairEnc (bitEncode : Bool → List Bool)
        (pairEnc (bitEncode : List Bool → List Bool)
          (pairEnc (bitEncode : List Bool → List Bool) bitEncode)))
      (bitEncode : List Bool → List Bool)
      (fun p : Bool × List Bool × List Bool × List Bool =>
        if p.1 && (p.2.1 == p.2.2.1) then p.2.2.2 else y₀)) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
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
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.branch (fun v => v == some true)
                    (.pop 2 (fun _ o => o)
                      (.branch (fun v => v == some true)
                        (.load (fun _ => none) (.goto fun _ => 3))
                        (.load (fun _ => none) (.goto fun _ => 4))))
                    (.pop 2 (fun _ o => o)
                      (.branch (fun v => v == some false)
                        (.load (fun _ => none) (.goto fun _ => 3))
                        (.load (fun _ => none) (.goto fun _ => 4))))))
                (.pop 2 (fun _ o => o)
                  (.branch (fun v => v.isSome)
                    (.load (fun _ => none) (.goto fun _ => 4))
                    (.load (fun _ => none) .halt))))
        | 4 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 4))
                (.load (fun _ => none) (.goto fun _ => 5)))
        | 5 =>
            .pop 2 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 5))
                (pushList 0 (bitEncode y₀) (.load (fun _ => none) .halt))) }
  have hp1 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkH3 (delimit u ++ rest) acc []⟩
        (some ⟨some 2, none, mkH3 rest (u.reverse ++ acc) []⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 1, none, mkH3 (delimit [] ++ rest) acc []⟩ =
            some ⟨some 2, none, mkH3 rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkH3, List.head?_cons, List.tail_cons, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro rest acc
        have hstep : tm.step ⟨some 1, none, mkH3 (delimit (b :: t) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkH3 (delimit t ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkH3,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            update_mkH3_0, update_mkH3_1]
          rfl
        have hrest := ih rest (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp2 : ∀ (r s0 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkH3 s0 r acc⟩
        (some ⟨some 3, none, mkH3 s0 [] (r.reverse ++ acc)⟩)
        (r.length + 1) := by
    intro r
    induction r with
    | nil =>
        intro s0 acc
        have hstep : tm.step ⟨some 2, none, mkH3 s0 [] acc⟩ =
            some ⟨some 3, none, mkH3 s0 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_1]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s0 acc
        have hstep : tm.step ⟨some 2, none, mkH3 s0 (b :: t) acc⟩ =
            some ⟨some 2, none, mkH3 s0 t (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, update_mkH3_1, update_mkH3_2]
          rfl
        have hrest := ih s0 (b :: acc)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrest ⊢
        exact evalsToInTime_step hstep hrest
  have hp4 : ∀ (s0 s2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH3 s0 [] s2⟩
        (some ⟨some 5, none, mkH3 [] [] s2⟩)
        (s0.length + 1) := by
    intro s0
    induction s0 with
    | nil =>
        intro s2
        have hstep : tm.step ⟨some 4, none, mkH3 [] [] s2⟩ =
            some ⟨some 5, none, mkH3 [] [] s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_0]
          rfl
        simp only [List.length_nil, List.reverse_nil, List.nil_append, List.flatMap_nil, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        intro s2
        have hstep : tm.step ⟨some 4, none, mkH3 (b :: t) [] s2⟩ =
            some ⟨some 4, none, mkH3 t [] s2⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_0]
          rfl
        exact evalsToInTime_step hstep (ih s2)
  have hp5 : ∀ (s2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 5, none, mkH3 [] [] s2⟩
        (some ⟨none, none, mkH3 (bitEncode y₀) [] []⟩)
        (s2.length + 1) := by
    intro s2
    induction s2 with
    | nil =>
        have hstep : tm.step ⟨some 5, none, mkH3 [] [] []⟩ =
            some ⟨none, none, mkH3 (bitEncode y₀) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, update_mkH3_2, stepAux_pushList, update_mkH3_0,
            List.append_nil]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b t ih =>
        have hstep : tm.step ⟨some 5, none, mkH3 [] [] (b :: t)⟩ =
            some ⟨some 5, none, mkH3 [] [] t⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, update_mkH3_2]
          rfl
        exact evalsToInTime_step hstep ih
  have hpFail : ∀ (s0 s2 : List Bool),
      EvalsToInTime tm.step
        ⟨some 4, none, mkH3 s0 [] s2⟩
        (some ⟨none, none, mkH3 (bitEncode y₀) [] []⟩)
        (s0.length + s2.length + 2) := by
    intro s0 s2
    have h := (hp4 s0 s2).trans _ _ _ _ _ _ (hp5 s2)
    have hbound : s2.length + 1 + (s0.length + 1) ≤ s0.length + s2.length + 2 := by omega
    exact evalsToInTime_mono h hbound
  have hp3 : ∀ (ev eu ey : List Bool),
      EvalsToInTime tm.step
        ⟨some 3, none, mkH3 (delimit ev ++ ey) [] eu⟩
        (some ⟨none, none, mkH3 (if eu == ev then ey else bitEncode y₀) [] []⟩)
        (3 * ev.length + eu.length + ey.length + 4) := by
    intro ev
    induction ev with
    | nil =>
        intro eu ey
        cases eu with
        | nil =>
            have hstep : tm.step ⟨some 3, none, mkH3 (delimit [] ++ ey) [] []⟩ =
                some ⟨none, none, mkH3 ey [] []⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                List.nil_append, mkH3, List.head?_cons, List.tail_cons, List.head?_nil,
                List.tail_nil, Option.isSome_none, cond_false, update_mkH3_0, update_mkH3_2]
              rfl
            have h := evalsToInTime_step hstep (EvalsToInTime.refl _ _)
            have hbound : 1 ≤ 3 * ([] : List Bool).length + ([] : List Bool).length + ey.length + 4 := by
              simp
            have hbeq : (([] : List Bool) == ([] : List Bool)) = true := rfl
            simp only [hbeq, ↓reduceIte]
            exact evalsToInTime_mono h hbound
        | cons a ta =>
            have hstep : tm.step ⟨some 3, none, mkH3 (delimit [] ++ ey) [] (a :: ta)⟩ =
                some ⟨some 4, none, mkH3 ey [] ta⟩ := by
              simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                List.nil_append, mkH3, List.head?_cons, List.tail_cons, Option.isSome_some,
                cond_true, update_mkH3_0, update_mkH3_2]
              rfl
            have hchain := evalsToInTime_step hstep (hpFail ey ta)
            have hbound :
                ey.length + ta.length + 2 + 1 ≤
                  3 * ([] : List Bool).length + (a :: ta).length + ey.length + 4 := by
              simp; omega
            have hbeq : ((a :: ta) == ([] : List Bool)) = false := rfl
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact evalsToInTime_mono hchain hbound
    | cons b tb ih =>
        intro eu ey
        cases eu with
        | nil =>
            cases b with
            | true =>
                have hstep : tm.step ⟨some 3, none, mkH3 (delimit (true :: tb) ++ ey) [] []⟩ =
                    some ⟨some 4, none, mkH3 (delimit tb ++ ey) [] []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                    mkH3, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
                    beq_self_eq_true, cond_true, update_mkH3_0, update_mkH3_2]
                  rfl
                have hchain := evalsToInTime_step hstep (hpFail (delimit tb ++ ey) [])
                have hbound :
                    (delimit tb ++ ey).length + ([] : List Bool).length + 2 + 1 ≤
                      3 * (true :: tb).length + ([] : List Bool).length + ey.length + 4 := by
                  simp [length_delimit]; omega
                have hbeq : (([] : List Bool) == (true :: tb)) = false := rfl
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                exact evalsToInTime_mono hchain hbound
            | false =>
                have hstep : tm.step ⟨some 3, none, mkH3 (delimit (false :: tb) ++ ey) [] []⟩ =
                    some ⟨some 4, none, mkH3 (delimit tb ++ ey) [] []⟩ := by
                  simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                    mkH3, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
                    beq_self_eq_true, cond_true, update_mkH3_0, update_mkH3_2]
                  rfl
                have hchain := evalsToInTime_step hstep (hpFail (delimit tb ++ ey) [])
                have hbound :
                    (delimit tb ++ ey).length + ([] : List Bool).length + 2 + 1 ≤
                      3 * (false :: tb).length + ([] : List Bool).length + ey.length + 4 := by
                  simp [length_delimit]; omega
                have hbeq : (([] : List Bool) == (false :: tb)) = false := rfl
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                exact evalsToInTime_mono hchain hbound
        | cons a ta =>
            cases b <;> cases a
            · -- false, false (match)
              have hstep : tm.step
                  ⟨some 3, none, mkH3 (delimit (false :: tb) ++ ey) [] (false :: ta)⟩ =
                  some ⟨some 3, none, mkH3 (delimit tb ++ ey) [] ta⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                  mkH3, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true,
                  update_mkH3_0, update_mkH3_2]
                rfl
              have hchain := evalsToInTime_step hstep (ih ta ey)
              have hbound :
                  3 * tb.length + ta.length + ey.length + 4 + 1 ≤
                    3 * (false :: tb).length + (false :: ta).length + ey.length + 4 := by
                simp; omega
              have hbeq : ((false :: ta) == (false :: tb)) = (ta == tb) := rfl
              rw [hbeq]
              exact evalsToInTime_mono hchain hbound
            · -- false, true (mismatch)
              have hstep : tm.step
                  ⟨some 3, none, mkH3 (delimit (false :: tb) ++ ey) [] (true :: ta)⟩ =
                  some ⟨some 4, none, mkH3 (delimit tb ++ ey) [] ta⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                  mkH3, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true,
                  update_mkH3_0, update_mkH3_2]
                rfl
              have hchain := evalsToInTime_step hstep (hpFail (delimit tb ++ ey) ta)
              have hbound :
                  (delimit tb ++ ey).length + ta.length + 2 + 1 ≤
                    3 * (false :: tb).length + (true :: ta).length + ey.length + 4 := by
                simp [length_delimit]; omega
              have hbeq : ((true :: ta) == (false :: tb)) = false := rfl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact evalsToInTime_mono hchain hbound
            · -- true, false (mismatch)
              have hstep : tm.step
                  ⟨some 3, none, mkH3 (delimit (true :: tb) ++ ey) [] (false :: ta)⟩ =
                  some ⟨some 4, none, mkH3 (delimit tb ++ ey) [] ta⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                  mkH3, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true,
                  update_mkH3_0, update_mkH3_2]
                rfl
              have hchain := evalsToInTime_step hstep (hpFail (delimit tb ++ ey) ta)
              have hbound :
                  (delimit tb ++ ey).length + ta.length + 2 + 1 ≤
                    3 * (true :: tb).length + (false :: ta).length + ey.length + 4 := by
                simp [length_delimit]; omega
              have hbeq : ((false :: ta) == (true :: tb)) = false := rfl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact evalsToInTime_mono hchain hbound
            · -- true, true (match)
              have hstep : tm.step
                  ⟨some 3, none, mkH3 (delimit (true :: tb) ++ ey) [] (true :: ta)⟩ =
                  some ⟨some 3, none, mkH3 (delimit tb ++ ey) [] ta⟩ := by
                simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
                  mkH3, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true,
                  update_mkH3_0, update_mkH3_2]
                rfl
              have hchain := evalsToInTime_step hstep (ih ta ey)
              have hbound :
                  3 * tb.length + ta.length + ey.length + 4 + 1 ≤
                    3 * (true :: tb).length + (true :: ta).length + ey.length + 4 := by
                simp; omega
              have hbeq : ((true :: ta) == (true :: tb)) = (ta == tb) := rfl
              rw [hbeq]
              exact evalsToInTime_mono hchain hbound
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 7
    outputsFun := fun p => by
      rcases p with ⟨ok, u, v, y⟩
      set eu := bitEncode u
      set ev := bitEncode v
      set ey := bitEncode y
      have hlen :
          (pairEnc (bitEncode : Bool → List Bool)
            (pairEnc (bitEncode : List Bool → List Bool)
              (pairEnc (bitEncode : List Bool → List Bool) bitEncode)) (ok, u, v, y)).length =
          3 + (2 * eu.length + 1 + (2 * ev.length + 1 + ey.length)) := by
        simp [pairEnc, length_delimit, eu, ev, ey]; rfl
      cases ok with
      | false =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool)
                  (pairEnc (bitEncode : List Bool → List Bool)
                    (pairEnc (bitEncode : List Bool → List Bool) bitEncode))
                  (false, u, v, y))) =
              ⟨some 0, none, mkH3 (true :: false :: false :: (delimit eu ++ (delimit ev ++ ey))) [] []⟩ := by
            change initList tm (List.map id (true :: false :: false :: (delimit eu ++ (delimit ev ++ ey)))) = _
            rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode y₀)) =
              ⟨none, none, mkH3 (bitEncode y₀) [] []⟩ := by
            change haltList tm (List.map id (bitEncode y₀)) = _
            rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have h0 : tm.step
              ⟨some 0, none, mkH3 (true :: false :: false :: (delimit eu ++ (delimit ev ++ ey))) [] []⟩ =
              some ⟨some 4, none, mkH3 (delimit eu ++ (delimit ev ++ ey)) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
              update_mkH3_0]
            rfl
          have hchain := evalsToInTime_step h0 (hpFail (delimit eu ++ (delimit ev ++ ey)) [])
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (delimit eu ++ (delimit ev ++ ey)).length + ([] : List Bool).length + 2 + 1 ≤
                (Polynomial.C 3 * Polynomial.X + Polynomial.C 7).eval
                  (pairEnc (bitEncode : Bool → List Bool)
                    (pairEnc (bitEncode : List Bool → List Bool)
                      (pairEnc (bitEncode : List Bool → List Bool) bitEncode))
                    (false, u, v, y)).length := by
            rw [hlen]; simp [length_delimit]; omega
          have hcond : (if (false && (u == v)) = true then y else y₀) = y₀ := rfl
          rw [hcond]
          exact evalsToInTime_mono hchain hbound
      | true =>
          have hinit : initList tm (List.map (Equiv.refl Bool).invFun
                (pairEnc (bitEncode : Bool → List Bool)
                  (pairEnc (bitEncode : List Bool → List Bool)
                    (pairEnc (bitEncode : List Bool → List Bool) bitEncode))
                  (true, u, v, y))) =
              ⟨some 0, none, mkH3 (true :: true :: false :: (delimit eu ++ (delimit ev ++ ey))) [] []⟩ := by
            change initList tm (List.map id (true :: true :: false :: (delimit eu ++ (delimit ev ++ ey)))) = _
            rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
          have h0 : tm.step
              ⟨some 0, none, mkH3 (true :: true :: false :: (delimit eu ++ (delimit ev ++ ey))) [] []⟩ =
              some ⟨some 1, none, mkH3 (delimit eu ++ (delimit ev ++ ey)) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkH3, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, update_mkH3_0]
            rfl
          have h1 := hp1 eu (delimit ev ++ ey) []
          simp only [List.append_nil] at h1
          have h2 := hp2 eu.reverse (delimit ev ++ ey) []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
          have h3 := hp3 ev eu ey
          have heq_beq : (eu == ev) = (u == v) := by
            cases h : (u == v)
            · simp only [beq_eq_false_iff_ne] at h ⊢
              intro he
              exact h (bitEncode_injective he)
            · simp only [beq_iff_eq] at h ⊢
              exact congrArg bitEncode h
          rw [heq_beq] at h3
          have hchain := evalsToInTime_step h0 ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3)
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
                (bitEncode (if true && (u == v) then y else y₀))) =
              ⟨none, none, mkH3 (if u == v then ey else bitEncode y₀) [] []⟩ := by
            change haltList tm (List.map id (bitEncode (if u == v then y else y₀))) = _
            rw [List.map_id]
            cases (u == v) <;>
              (unfold haltList; congr 1; funext k; fin_cases k <;> rfl)
          rw [← hinit, ← hhalt] at hchain
          have hbound :
              (3 * ev.length + eu.length + ey.length + 4) + ((eu.length + 1) + (eu.length + 1)) + 1 ≤
                (Polynomial.C 3 * Polynomial.X + Polynomial.C 7).eval
                  (pairEnc (bitEncode : Bool → List Bool)
                    (pairEnc (bitEncode : List Bool → List Bool)
                      (pairEnc (bitEncode : List Bool → List Bool) bitEncode))
                    (true, u, v, y)).length := by
            rw [hlen]; simp; omega
          exact evalsToInTime_mono hchain hbound }⟩

end KMT03Machines

section MainProof

private theorem main_proof :
    OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1.H1 := by
  intro L₁ L₂ ⟨f, hf_poly, hf_red⟩ ⟨y₀, hy₀⟩ ⟨P, ⟨hP_poly, hP_range⟩, hP_opt⟩
  let P' : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => y₀
    | some (π, y) => if P π == f y then y else y₀
  have hP'_poly : IsPolyTime P' := by
    have h1 := tm2_parseUndelimit
    have h2 := tm2_comp_nonempty h1
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapFst_nonempty (eβ := (bitEncode : List Bool → List Bool)) hP_poly))
    have h3 := tm2_comp_nonempty h2
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapSnd_nonempty (eα := (bitEncode : List Bool → List Bool))
          (tm2_dup (eα := (bitEncode : List Bool → List Bool)))))
    have h4 := tm2_comp_nonempty h3
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapSnd_nonempty (eα := (bitEncode : List Bool → List Bool))
          (tm2_mapFst_nonempty (eβ := (bitEncode : List Bool → List Bool)) hf_poly)))
    have h5 := tm2_comp_nonempty h4 (tm2_checkEqAndSelect y₀)
    have hfun :
        ((fun p : Bool × List Bool × List Bool × List Bool =>
            if p.1 && (p.2.1 == p.2.2.1) then p.2.2.2 else y₀) ∘
          (fun p : Bool × List Bool × List Bool × List Bool => (p.1, p.2.1, f p.2.2.1, p.2.2.2)) ∘
          (fun p : Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2, p.2.2)) ∘
          (fun p : Bool × List Bool × List Bool => (p.1, P p.2.1, p.2.2)) ∘
          parseUndelimit) = P' := by
      funext z
      simp only [Function.comp_apply, parseUndelimit, P']
      have haux : ∀ o : Option (List Bool × List Bool),
          (if ((match o with | none => (false, [], []) | some (π, y) => (true, π, y)).1 &&
              (P (match o with | none => (false, [], []) | some (π, y) => (true, π, y)).2.1 ==
                f (match o with | none => (false, [], []) | some (π, y) => (true, π, y)).2.2)) = true
           then (match o with | none => (false, [], []) | some (π, y) => (true, π, y)).2.2
           else y₀) =
          (match o with
           | none => y₀
           | some (π, y) => if (P π == f y) = true then y else y₀) := by
        rintro (_ | ⟨π, y⟩) <;> simp
      exact haux (undelimit z)
    rw [hfun] at h5
    exact h5
  have hP'_range : ∀ y, L₂ y ↔ ∃ z, P' z = y := by
    intro y
    constructor
    · intro hy
      have hy1 : L₁ (f y) = true := by rw [← hf_red y]; exact hy
      obtain ⟨π, hπ⟩ := (hP_range (f y)).mp hy1
      refine ⟨delimit π ++ y, ?_⟩
      simp [P', undelimit_delimit, hπ]
    · rintro ⟨z, rfl⟩
      simp only [P']
      cases hu : undelimit z with
      | none => exact hy₀
      | some p =>
          rcases p with ⟨π, y⟩
          by_cases heq : P π = f y
          · simp only [heq, beq_self_eq_true, ↓reduceIte]
            rw [hf_red y]
            exact (hP_range (f y)).mpr ⟨π, heq⟩
          · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
            exact hy₀
  refine ⟨P', ⟨hP'_poly, hP'_range⟩, ?_⟩
  intro Q ⟨hQ_poly, hQ_range⟩
  let Q₁ : List Bool → List Bool := fun z =>
    match splitHead z with
    | (true, π) => f (Q π)
    | (false, π) => P π
  have hQ₁_poly : IsPolyTime Q₁ := by
    have h1 := tm2_splitHead
    have h2 := tm2_comp_nonempty h1
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_dup (eα := (bitEncode : List Bool → List Bool))))
    have h3 := tm2_comp_nonempty h2
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapFst_nonempty (eβ := (bitEncode : List Bool → List Bool))
          (tm2_comp_nonempty hQ_poly hf_poly)))
    have h4 := tm2_comp_nonempty h3
      (tm2_mapSnd_nonempty (eα := (bitEncode : Bool → List Bool))
        (tm2_mapSnd_nonempty (eα := (bitEncode : List Bool → List Bool)) hP_poly))
    have h5 := tm2_comp_nonempty h4 (tm2_selectBool (e := (bitEncode : List Bool → List Bool)))
    have hfun :
        ((fun p : Bool × List Bool × List Bool => if p.1 then p.2.1 else p.2.2) ∘
          (fun p : Bool × List Bool × List Bool => (p.1, p.2.1, P p.2.2)) ∘
          (fun p : Bool × List Bool × List Bool => (p.1, (f ∘ Q) p.2.1, p.2.2)) ∘
          (fun p : Bool × List Bool => (p.1, p.2, p.2)) ∘
          splitHead) = Q₁ := by
      funext z
      cases z with
      | nil => simp [splitHead, Q₁]
      | cons b t => cases b <;> simp [splitHead, Q₁]
    rw [hfun] at h5
    exact h5
  have hQ₁_range : ∀ x, L₁ x ↔ ∃ z, Q₁ z = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨π, hπ⟩ := (hP_range x).mp hx
      exact ⟨false :: π, by simp [Q₁, splitHead, hπ]⟩
    · rintro ⟨z, rfl⟩
      cases z with
      | nil =>
          exact (hP_range (P [])).mpr ⟨[], rfl⟩
      | cons b π =>
          cases b with
          | false =>
              exact (hP_range (P π)).mpr ⟨π, rfl⟩
          | true =>
              have hQπ : L₂ (Q π) = true := (hQ_range (Q π)).mpr ⟨π, rfl⟩
              simpa [Q₁, splitHead, hf_red (Q π)] using hQπ
  obtain ⟨h, hh_poly, hh_sim⟩ := hP_opt Q₁ ⟨hQ₁_poly, hQ₁_range⟩
  let h' : List Bool → List Bool := fun π => delimit (h (true :: π)) ++ Q π
  have hh'_poly : IsPolyTime h' := by
    have h1 := tm2_dup (eα := (bitEncode : List Bool → List Bool))
    have h2 := tm2_comp_nonempty h1
      (tm2_mapFst_nonempty (eβ := (bitEncode : List Bool → List Bool))
        (tm2_comp_nonempty tm2_consTrue hh_poly))
    have h3 := tm2_comp_nonempty h2
      (tm2_mapSnd_nonempty (eα := (bitEncode : List Bool → List Bool)) hQ_poly)
    have h4 := tm2_comp_nonempty h3 tm2_delimitConcat
    have hfun :
        ((fun p : List Bool × List Bool => delimit p.1 ++ p.2) ∘
          (fun p : List Bool × List Bool => (p.1, Q p.2)) ∘
          (fun p : List Bool × List Bool => ((h ∘ fun π => true :: π) p.1, p.2)) ∘
          (fun π : List Bool => (π, π))) = h' := by
      funext π
      rfl
    rw [hfun] at h4
    exact h4
  refine ⟨h', hh'_poly, ?_⟩
  intro π
  have hsim : P (h (true :: π)) = f (Q π) := hh_sim (true :: π)
  simp [P', h', undelimit_delimit, hsim]

end MainProof

end OMA.KMT03Invariance

theorem OMA.solution : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1.H1 :=
  OMA.KMT03Invariance.main_proof
