import OMAReductions.R_opg_p_vs_np_R1_H2_R1

/-!
# Iterating a decision machine on growing prefixes

The clock stack contains one marker per remaining iteration. At each loop
entry the query and answer stacks hold the reversals of (y,p) and p in
their respective encodings. Loading the decision machine also copies its
input into the empty I/O stack. After the call, we restore the query and
push the new answer bit onto both stacks. Each call reads at most 3n+1
bits, since the prefix grows by one bit per marker popped.

The subroutine embedding and timing lemmas are from @mcmorrod-web,
PR #167253. The tape-transfer proofs adapt that file's mapFst machine.
-/

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d3e98762739a202f40f7148bda2b8d4b89fe4fa/proofs/ComplexityTheory.P_ne_NP.R5.H1.lean (via LTS Wiki)

open Computability StateTransition Turing OMA.S_opg_p_vs_np

namespace PrefixMachine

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

private def tapes (io query clock ans : List Bool) : Fin 4 → List Bool
  | 0 => io
  | 1 => query
  | 2 => clock
  | 3 => ans

private lemma upd_io (io query clock ans v : List Bool) :
    Function.update (tapes io query clock ans) 0 v =
      tapes v query clock ans := by
  funext k; fin_cases k <;> rfl

private lemma upd_query (io query clock ans v : List Bool) :
    Function.update (tapes io query clock ans) 1 v =
      tapes io v clock ans := by
  funext k; fin_cases k <;> rfl

private lemma upd_clock (io query clock ans v : List Bool) :
    Function.update (tapes io query clock ans) 2 v =
      tapes io query v ans := by
  funext k; fin_cases k <;> rfl

private lemma upd_ans (io query clock ans v : List Bool) :
    Function.update (tapes io query clock ans) 3 v =
      tapes io query clock v := by
  funext k; fin_cases k <;> rfl

private lemma rev_cons (b : Bool) (l q : List Bool) :
    (encodeBitsWithEnd (b :: l)).reverse ++ q =
      (encodeBitsWithEnd l).reverse ++ b :: true :: q := by
  simp [encodeBitsWithEnd]

end PrefixMachine

open PrefixMachine

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H3 := by
  intro D hD
  obtain ⟨m⟩ := hD
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 4 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := Fin 7 ⊕ M.Λ
      main := .inl 0
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 4 => Bool) (fun _ => 3) (M.m l)
        | .inl 0 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 1) (fun _ => true)
                  (.push (.inl 1) (fun s => s.1.getD false)
                    (.push (.inl 2) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl 0)))))
                (.push (.inl 1) (fun _ => false) (.goto fun _ => .inl 1)))
        | .inl 1 =>
            .pop (.inl 2) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2))
                (.goto fun _ => .inl 5))
        | .inl 2 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl 2))))
                (.goto fun _ => .inr M.main))
        | .inl 3 =>
            .pop (.inl 0) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 1) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 3)))
                (.goto fun _ => .inl 4))
        | .inl 4 =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.push (.inl 1) (fun s => s.1.getD false)
                (.push (.inl 3) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 1))))
        | .inl 5 =>
            .pop (.inl 1) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl 5))
                (.goto fun _ => .inl 6))
        | .inl 6 =>
            .pop (.inl 3) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl 0) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl 6)))
                .halt) }
  have prep : ∀ (l q k : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), (none, M.initialState),
           mkStk (tapes l q k []) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
           mkStk (tapes [] ((encodeBitsWithEnd l).reverse ++ q) (l.reverse ++ k) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro q k
        have hs : tm.step ⟨some (.inl 0), (none, M.initialState),
           mkStk (tapes [] q k []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), (none, M.initialState),
           mkStk (tapes [] (false :: q) k []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_io, update_mkStk_inl, upd_query]; rfl
        simp only [encodeBitsWithEnd, List.reverse_singleton, List.cons_append, List.nil_append, List.reverse_nil]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro q k
        have hs : tm.step ⟨some (.inl 0), (none, M.initialState),
           mkStk (tapes (b :: l) q k []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), (none, M.initialState),
           mkStk (tapes l (b :: true :: q) (b :: k) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_io, update_mkStk_inl, upd_query, update_mkStk_inl, upd_query, update_mkStk_inl, upd_clock]; rfl
        have hr := ih (b :: true :: q) (b :: k)
        rw [rev_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact evalsToInTime_step hs hr
  have stop (q a : List Bool) : tm.step ⟨some (.inl 1), (none, M.initialState),
     mkStk (tapes [] q [] a) (fun _ => [])⟩ =
      some ⟨some (.inl 5), (none, M.initialState),
     mkStk (tapes [] q [] a) (fun _ => [])⟩ := by
    change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
    dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
    simp only [Option.isSome_none, cond_false]
    congr 1; congr 1; erw [update_mkStk_inl, upd_clock]
  have tick (b : Bool) (k q a : List Bool) : tm.step ⟨some (.inl 1), (none, M.initialState),
     mkStk (tapes [] q (b :: k) a) (fun _ => [])⟩ =
      some ⟨some (.inl 2), (none, M.initialState),
     mkStk (tapes [] q k a) (fun _ => [])⟩ := by
    change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
    dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
    simp only [Option.isSome_some, cond_true]
    congr 1; congr 1; erw [update_mkStk_inl, upd_clock]
  have load : ∀ (l io k a : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), (none, M.initialState),
           mkStk (tapes io l k a) (initList M (io.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
           mkStk (tapes (l.reverse ++ io) [] k a) (initList M ((l.reverse ++ io).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro io k a
        have hs : tm.step ⟨some (.inl 2), (none, M.initialState),
           mkStk (tapes io [] k a) (initList M (io.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
           mkStk (tapes io [] k a) (initList M (io.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro io k a
        have hs : tm.step ⟨some (.inl 2), (none, M.initialState),
           mkStk (tapes io (b :: l) k a) (initList M (io.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 2), (none, M.initialState),
           mkStk (tapes (b :: io) l k a) (initList M ((b :: io).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query, update_mkStk_inl, upd_io, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext r
          by_cases hr : r = M.k₀
          · subst hr; simp [initList]
          · simp [initList, hr]
        have hr := ih (b :: io) k a
        have he : l.reverse ++ b :: io = (b :: l).reverse ++ io := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have restore (x : Bool) : ∀ (l q k a : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), (none, M.initialState),
           mkStk (tapes l q k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 4), (none, M.initialState),
           mkStk (tapes [] (l.reverse ++ q) k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro q k a
        have hs : tm.step ⟨some (.inl 3), (none, M.initialState),
           mkStk (tapes [] q k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), (none, M.initialState),
           mkStk (tapes [] q k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_io]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro q k a
        have hs : tm.step ⟨some (.inl 3), (none, M.initialState),
           mkStk (tapes (b :: l) q k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), (none, M.initialState),
           mkStk (tapes l (b :: q) k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_io, update_mkStk_inl, upd_query]; rfl
        have hr := ih (b :: q) k a
        have he : l.reverse ++ b :: q = (b :: l).reverse ++ q := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have save (x : Bool) (q k a : List Bool) : tm.step
      ⟨some (.inl 4), (none, M.initialState),
           mkStk (tapes [] q k a) (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk⟩ =
        some ⟨some (.inl 1), (none, M.initialState),
           mkStk (tapes [] (x :: q) k (x :: a)) (fun _ => [])⟩ := by
    have hhd : (haltList M ((encodeBool x).map m.outputAlphabet.invFun)).stk M.k₁ =
        [m.outputAlphabet.invFun x] := by simp [haltList]; rfl
    change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
    dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim]
    rw [hhd]
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.tail_cons]
    congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_query, update_mkStk_inl, upd_ans]
    dsimp only [mkStk]; congr 1
    · simp [m.outputAlphabet.apply_symm_apply]; rfl
    · funext r
      by_cases hr : r = M.k₁
      · subst hr; simp
      · simp [haltList, hr]
  have clearQuery : ∀ (l a : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), (none, M.initialState),
           mkStk (tapes [] l [] a) (fun _ => [])⟩
        (some ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes [] [] [] a) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro a
        have hs : tm.step ⟨some (.inl 5), (none, M.initialState),
           mkStk (tapes [] [] [] a) (fun _ => [])⟩ =
            some ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes [] [] [] a) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a
        have hs : tm.step ⟨some (.inl 5), (none, M.initialState),
           mkStk (tapes [] (b :: l) [] a) (fun _ => [])⟩ =
            some ⟨some (.inl 5), (none, M.initialState),
           mkStk (tapes [] l [] a) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query]
        have hr := ih a
        exact evalsToInTime_step hs hr
  have finish : ∀ (l io : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes io [] [] l) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState),
           mkStk (tapes (l.reverse ++ io) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro io
        have hs : tm.step ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes io [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState),
           mkStk (tapes io [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_ans]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro io
        have hs : tm.step ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes io [] [] (b :: l)) (fun _ => [])⟩ =
            some ⟨some (.inl 6), (none, M.initialState),
           mkStk (tapes (b :: io) [] [] l) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_ans, update_mkStk_inl, upd_io]; rfl
        have hr := ih (b :: io)
        have he : l.reverse ++ b :: io = (b :: l).reverse ++ io := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
    funext r; unfold initList; dsimp only; split_ifs with hr
    · cases hr; rfl
    · rfl
  let grow (y p : List Bool) := p ++ [D (encodeBitPair (y, p))]
  let query (y p : List Bool) := (encodeBitPair (y, p)).reverse
  have len (y p : List Bool) : (query y p).length = 2 * y.length + 1 + p.length := by
    unfold query
    rw [ List.length_reverse, OMA.R_opg_p_vs_np_R1_H2_R1.pair_length]
  have stepQuery (y p : List Bool) :
      query y (grow y p) = D (encodeBitPair (y,p)) :: query y p := by
    simp [query, grow, encodeBitPair, List.reverse_append]
  have loop (y : List Bool) : ∀ (k p : List Bool), k.length + p.length = y.length →
      EvalsToInTime tm.step
        ⟨some (.inl 1), (none, M.initialState),
           mkStk (tapes [] (query y p) k p.reverse) (fun _ => [])⟩
        (some ⟨some (.inl 1), (none, M.initialState),
           mkStk (tapes [] (query y ((grow y)^[k.length] p)) [] ((grow y)^[k.length] p).reverse) (fun _ => [])⟩)
        ((m.time.eval (3 * y.length + 1) + 6 * y.length + 6) * k.length) := by
    intro k
    induction k with
    | nil =>
        intro p _
        rw [List.length_nil, Nat.mul_zero, Function.iterate_zero_apply]
        exact EvalsToInTime.refl _ _
    | cons b k ih =>
        intro p h
        let z := encodeBitPair (y,p)
        have hz : z.length ≤ 3 * y.length + 1 := by
          unfold z
          rw [OMA.R_opg_p_vs_np_R1_H2_R1.pair_length]
          simp only [List.length_cons] at h
          omega
        have r1 := load z.reverse [] k p.reverse
        rw [hnilM, List.reverse_reverse, List.append_nil, List.length_reverse] at r1
        have r2 := evalsToInTime_embed (Γ_H := fun _ : Fin 4 => Bool)
          (fun _ => 3) tm.m (fun _ => rfl) none (tapes z [] k p.reverse) (m.outputsFun z)
        have r3 := restore (D z) z [] k p.reverse
        rw [List.append_nil] at r3
        have r4 := evalsToInTime_step (save (D z) z.reverse k p.reverse) (EvalsToInTime.refl _ _)
        have call := evalsToInTime_step (tick b k z.reverse p.reverse)
          (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4)
        have hrest := ih (grow y p) (by simp only [List.length_cons] at h; simp [grow]; omega)
        have nextRev : (grow y p).reverse = D z :: p.reverse := by simp [grow, z]
        rw [stepQuery, nextRev] at hrest
        have run := evalsToInTime_trans call hrest
        rw [List.length_cons, Function.iterate_succ_apply, Nat.mul_succ]
        exact evalsToInTime_mono run (by
          have hm := poly_eval_mono m.time hz
          simp only [id_eq]
          omega)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := (m.time.comp (Polynomial.C 3 * Polynomial.X + 1) +
      Polynomial.C 6 * Polynomial.X + Polynomial.C 6) * Polynomial.X +
      Polynomial.C 5 * Polynomial.X + Polynomial.C 5
    outputsFun := fun y => by
      let p := (grow y)^[y.length] []
      have hplen (n : ℕ) : ((grow y)^[n] []).length = n := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply']; simp [grow, ih]
      have hp : p.length = y.length := hplen _
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun y) =
          ⟨some (.inl 0), (none, M.initialState),
           mkStk (tapes y [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext r; cases r with
        | inl r => fin_cases r <;> (simp [tm, mkStk, tapes]; try rfl)
        | inr r => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun p) =
          ⟨none, (none, M.initialState),
           mkStk (tapes p [] [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext r; cases r with
        | inl r => fin_cases r <;> (simp [tm, mkStk, tapes]; try rfl)
        | inr r => simp [tm, mkStk]
      have r1 := prep y [] []
      have hq : (encodeBitsWithEnd y).reverse ++ [] = query y [] := by
        simp [query, encodeBitPair]
      rw [hq, List.append_nil] at r1
      have r2 := loop y y.reverse [] (by simp)
      rw [List.length_reverse] at r2
      have r3 := evalsToInTime_step (stop (query y p) p.reverse)
        (clearQuery (query y p) p.reverse)
      have r4 := finish p.reverse []
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at r4
      have run := evalsToInTime_trans (evalsToInTime_trans r1 r2) (evalsToInTime_trans r3 r4)
      rw [← hinit, ← hhalt] at run
      exact evalsToInTime_mono run (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, id_eq, len, hp]
        omega) }⟩

