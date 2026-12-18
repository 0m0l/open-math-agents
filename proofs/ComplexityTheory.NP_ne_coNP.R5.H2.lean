import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R5

-- Credit: @longvvy

/-!
# Proof of `ComplexityTheory.NP_ne_coNP.R5.H2`

Given polynomials `p q : Polynomial ℕ` and any polynomial-time verifier
`R : List Bool × List Bool → Bool`, we prove that
`fun xt : List Bool × List Bool => match undelimit xt.2 with | none => false | some (w, v) => decide (w.length ≤ p.eval xt.1.length) && decide (v.length ≤ q.eval (delimit xt.1 ++ w).length) && R (delimit xt.1 ++ w, v)`
is polynomial-time computable (`ComplexityTheory.IsPolyTime`).

## Proof structure
1. **Sequential composition (`seqComp`)**: Polynomial-time `FinTM2` machines compose in polynomial time.
2. **Guarded verifier runner (`runIfSomeTM`)**: Wraps any `TM2ComputableInPolyTime` machine for `R`
   using intermediate encoding `optPairEnc : Option (List Bool × List Bool) → List Bool`
   (`none ↦ []`, `some p ↦ true :: bitEncode p`). One entry state peeks the input stack: if empty
   it outputs `false` and halts; otherwise it strips the leading `true` and executes `R`.
3. **Two-stage Horner & delimiter preprocessor (`prep2TM p q`)**: A 10-stack `FinTM2` decodes
   `bitEncode (x, t)`, parses `undelimit t` on the fly into `(w, v)` (rejecting to `[]` if malformed),
   evaluates `p.eval x.length` via Horner's rule, checks `w.length ≤ p.eval x.length`, builds
   `(delimit x ++ w).length = 2 * x.length + 1 + w.length`, evaluates `q.eval (delimit x ++ w).length`
   via the same parameterized Horner engine, checks `v.length ≤ q.eval (delimit x ++ w).length`, and
   writes `optPairEnc (some (delimit x ++ w, v))` on accept or `[]` on reject.
4. **Assembly**: `seqComp` on `prep2TM p q` and `runIfSomeTM M` yields the exact target verifier.
-/

namespace NPneCoNPR5H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition Function Finset

local instance instFinTM2KDec (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instFinTM2KFin (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instFinTM2ΛFin (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instFinTM2σFin (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instFinTM2Γk₀Fin (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

section StackBound

/-- Maximum number of `push` operations executed in one evaluation of a `TM2.Stmt`. -/
private def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

private def totalStkLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k : tm.K, (S k).length

private lemma totalStkLen_update_cons (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (x : tm.Γ k) :
    totalStkLen tm (update S k (x :: S k)) = totalStkLen tm S + 1 := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (x :: S k) j).length) =
      update (fun j => (S j).length) k ((S k).length + 1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  omega

private lemma totalStkLen_update_tail (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    totalStkLen tm (update S k (S k).tail) ≤ totalStkLen tm S := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (S k).tail j).length) =
      update (fun j => (S j).length) k (S k).tail.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have htail : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

private lemma totalStkLen_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    totalStkLen tm (TM2.stepAux q v S).stk ≤ totalStkLen tm S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    rw [totalStkLen_update_cons] at h1
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail tm S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih2 v S
      omega
    · simp only [Bool.cond_true]
      have h := ih1 v S
      omega
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

/-- Uniform per-step stack growth bound of a `FinTM2`. -/
private def maxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => pushCount (tm.m l))

private lemma totalStkLen_iter (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') :
    totalStkLen tm c'.stk ≤ totalStkLen tm c.stk + maxPush tm * t := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have hstep : flip bind tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (tm.m lbl) v S) := rfl
      rw [hstep] at h
      have hrec := ih (TM2.stepAux (tm.m lbl) v S) h
      have h1 := totalStkLen_stepAux tm (tm.m lbl) v S
      have h2 : pushCount (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (Finset.mem_univ lbl)
      have hmul : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
      dsimp only
      omega

private lemma totalStkLen_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    totalStkLen tm (initList tm s).stk = s.length := by
  unfold totalStkLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

private lemma totalStkLen_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    totalStkLen tm (haltList tm s).stk = s.length := by
  unfold totalStkLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

private lemma output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + maxPush tm * m := by
  have hiter := totalStkLen_iter tm h.steps (initList tm l) (haltList tm l') h.evals_in_steps
  rw [totalStkLen_initList, totalStkLen_haltList] at hiter
  have hle : maxPush tm * h.steps ≤ maxPush tm * m := Nat.mul_le_mul_left _ h.steps_le_m
  omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

end StackBound

section SeqMachine

variable {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool} {ec : γ → List γΓ}
variable {A : α → β} {B : β → γ}

/-- Stack index type for the sequential composition of `M₁` and `M₂`:
`none` is a `Bool` scratch stack; `some (inl k)` are `M₁`'s stacks; `some (inr k)` are `M₂`'s stacks. -/
private abbrev SeqK (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  Option (M₁.tm.K ⊕ M₂.tm.K)

private abbrev seqΓ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    SeqK M₁ M₂ → Type
  | none => Bool
  | some (Sum.inl k) => M₁.tm.Γ k
  | some (Sum.inr k) => M₂.tm.Γ k

/-- Label type: `inl l` runs `M₁`, `inr (inl l)` runs `M₂`, `inr (inr 0/1)` are the two transfer loops. -/
private abbrev SeqΛ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ Fin 2

/-- State type: `(M₁.σ, M₂.σ, transfer buffer)`. -/
private abbrev Seqσ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.σ × M₂.tm.σ × Option Bool

/-- Lift a statement of `M₁` into the composed machine, redirecting `halt` to `transfer1`. -/
private def liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (liftStmt₁ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt₁ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt₁ M₁ M₂ q₁) (liftStmt₁ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr 0))

/-- Lift a statement of `M₂` into the composed machine, keeping `halt` as `halt`. -/
private def liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q₁) (liftStmt₂ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

/-- Transfer loop 1: pop from `M₁`'s output stack, decode via `M₁.outputAlphabet`, push to scratch `none`. -/
private def transfer1Stmt (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop (some (Sum.inl M₁.tm.k₁)) (fun s o => (s.1, s.2.1, o.map M₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push none (fun s => s.2.2.getD false)
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 0)))))
      (.goto (fun _ => Sum.inr (Sum.inr 1))))

/-- Transfer loop 2: pop from scratch `none`, encode via `M₂.inputAlphabet.symm`, push to `M₂`'s input stack. -/
private def transfer2Stmt (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop none (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (some (Sum.inr M₂.tm.k₀)) (fun s => M₂.inputAlphabet.symm (s.2.2.getD false))
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 1)))))
      (.goto (fun _ => Sum.inr (Sum.inl M₂.tm.main))))

/-- The sequentially composed `FinTM2`. -/
private def seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) : FinTM2 where
  K := SeqK M₁ M₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := some (Sum.inl M₁.tm.k₀)
  k₁ := some (Sum.inr M₂.tm.k₁)
  Γ := seqΓ M₁ M₂
  Λ := SeqΛ M₁ M₂
  main := Sum.inl M₁.tm.main
  ΛFin := inferInstance
  σ := Seqσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := inferInstance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m := fun l =>
    match l with
    | Sum.inl l₁ => liftStmt₁ M₁ M₂ (M₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftStmt₂ M₁ M₂ (M₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => transfer1Stmt M₁ M₂
    | Sum.inr (Sum.inr 1) => transfer2Stmt M₁ M₂

/-- Assemble a stack function for `seqTM` from a scratch stack, `M₁` stacks, and `M₂` stacks. -/
private def mkStk (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B)
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k : SeqK M₁ M₂, List (seqΓ M₁ M₂ k)
  | none => sc
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

private lemma mkStk_update₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₁.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inl k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inl k)) val =
      mkStk M₁ M₂ sc (update S₁ k val) S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · by_cases h : j₁ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]

private lemma mkStk_update₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₂.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inr k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inr k)) val =
      mkStk M₁ M₂ sc S₁ (update S₂ k val) := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j₂ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private lemma mkStk_update_sc (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (val : List (seqΓ M₁ M₂ none)) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) none val =
      mkStk M₁ M₂ val S₁ S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂) <;> simp [Function.update, mkStk]

/-- Lift a configuration of `M₁` into Phase 1 of `seqTM` (with `none` redirected to `transfer1`). -/
private def liftCfg₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₁.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := match c.l with
       | some l₁ => some (Sum.inl l₁)
       | none => some (Sum.inr (Sum.inr 0))
  var := (c.var, M₂.tm.initialState, none)
  stk := mkStk M₁ M₂ [] c.stk (fun _ => [])

/-- Lift a configuration of `M₂` into Phase 3 of `seqTM`. -/
private def liftCfg₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₂.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := c.l.map (fun l₂ => Sum.inr (Sum.inl l₂))
  var := (M₁.tm.initialState, c.var, none)
  stk := mkStk M₁ M₂ [] (fun _ => []) c.stk

private lemma stepAux_liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₁ M₁ M₂ q) (v, M₂.tm.initialState, none) (mkStk M₁ M₂ [] S (fun _ => [])) =
      liftCfg₁ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₁, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase1_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₁ M₁ M₂ c)) = some (liftCfg₁ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₁ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₁.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₁.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₁.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₁.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₁ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₁ M₁ M₂ (TM2.stepAux (M₁.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₁ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₁.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₁.tm.m lbl) v S) h

private lemma stepAux_liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₂ M₁ M₂ q) (M₁.tm.initialState, v, none) (mkStk M₁ M₂ [] (fun _ => []) S) =
      liftCfg₂ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₂, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase3_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₂ M₁ M₂ c)) = some (liftCfg₂ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₂ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₂.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₂.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₂.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₂.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₂ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₂ M₁ M₂ (TM2.stepAux (M₂.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₂ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₂.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₂.tm.m lbl) v S) h

/-- Single-stack helper for `M₁`'s output stack. -/
private def singleStk₁ (M₁ : TM2ComputableInPolyTime ea eb A) (L : List (M₁.tm.Γ M₁.tm.k₁)) :
    ∀ k, List (M₁.tm.Γ k) :=
  fun k =>
    @dite (List (M₁.tm.Γ k)) (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
      (fun h => by rw [h]; exact L) (fun _ => [])

/-- Single-stack helper for `M₂`'s input stack. -/
private def singleStk₂ (M₂ : TM2ComputableInPolyTime eb ec B) (L : List (M₂.tm.Γ M₂.tm.k₀)) :
    ∀ k, List (M₂.tm.Γ k) :=
  fun k =>
    @dite (List (M₂.tm.Γ k)) (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
      (fun h => by rw [h]; exact L) (fun _ => [])

private lemma singleStk₁_update (M₁ : TM2ComputableInPolyTime ea eb A)
    (L L' : List (M₁.tm.Γ M₁.tm.k₁)) :
    update (singleStk₁ M₁ L) M₁.tm.k₁ L' = singleStk₁ M₁ L' := by
  funext k
  by_cases h : k = M₁.tm.k₁
  · subst h; simp [Function.update, singleStk₁]
  · simp [Function.update, singleStk₁, h]

private lemma singleStk₂_update (M₂ : TM2ComputableInPolyTime eb ec B)
    (L L' : List (M₂.tm.Γ M₂.tm.k₀)) :
    update (singleStk₂ M₂ L) M₂.tm.k₀ L' = singleStk₂ M₂ L' := by
  funext k
  by_cases h : k = M₂.tm.k₀
  · subst h; simp [Function.update, singleStk₂]
  · simp [Function.update, singleStk₂, h]

private lemma singleStk₁_nil (M₁ : TM2ComputableInPolyTime ea eb A) :
    singleStk₁ M₁ [] = fun _ => [] := by
  funext k
  unfold singleStk₁
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₂_nil (M₂ : TM2ComputableInPolyTime eb ec B) :
    singleStk₂ M₂ [] = fun _ => [] := by
  funext k
  unfold singleStk₂
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₁_self (M₁ : TM2ComputableInPolyTime ea eb A)
    (L : List (M₁.tm.Γ M₁.tm.k₁)) : singleStk₁ M₁ L M₁.tm.k₁ = L := by
  simp [singleStk₁]

private lemma singleStk₂_self (M₂ : TM2ComputableInPolyTime eb ec B)
    (L : List (M₂.tm.Γ M₂.tm.k₀)) : singleStk₂ M₂ L M₂.tm.k₀ = L := by
  simp [singleStk₂]

/-- Phase 2a (`transfer1`): pops `L` from `M₁`'s output stack and pushes `L.reverse` onto scratch `none`. -/
private lemma transfer1_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List Bool) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 0)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ acc (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
    some ⟨some (Sum.inr (Sum.inr 1)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ (L.reverse ++ acc) (fun _ => []) (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (fun _ => []) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false]
      rw [mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₁_update, singleStk₁_nil]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: acc) (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm))
          (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [Equiv.apply_symm_apply, mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq),
        singleStk₁_update, mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

/-- Phase 2b (`transfer2`): pops `L` from scratch `none` and pushes `L.reverse` onto `M₂`'s input stack. -/
private lemma transfer2_iter (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List Bool) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 1)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
    some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ [] (fun _ => [])
        (singleStk₂ M₂ ((L.reverse ++ acc).map M₂.inputAlphabet.symm))⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ ((b :: acc).map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      dsimp only [mkStk]
      rw [singleStk₂_self, mkStk_update₂ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₂_update]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma initList_seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₀)) :
    initList (seqTM M₁ M₂) s = liftCfg₁ M₁ M₂ (initList M₁.tm s) := by
  unfold initList liftCfg₁
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · by_cases hk : k₁ = M₁.tm.k₀
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]
  · simp [mkStk, seqTM]

private lemma haltList_seqTM (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₁)) :
    liftCfg₂ M₁ M₂ (haltList M₂.tm s) = haltList (seqTM M₁ M₂) s := by
  unfold haltList liftCfg₂
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · simp [mkStk, seqTM]
  · by_cases hk : k₂ = M₂.tm.k₁
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]

/-- Full sequential composition of two polynomial-time `FinTM2` computations (intermediate alphabet `Bool`). -/
noncomputable def seqComp
    (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2ComputableInPolyTime ea ec (B ∘ A) :=
  let C : ℕ := maxPush M₁.tm
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * M₁.time
  { tm := seqTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
    outputsFun := fun a =>
      let h₁ := M₁.outputsFun a
      let h₂ := M₂.outputsFun (A a)
      let out₁ : List Bool := eb (A a)
      let e1 : EvalsTo (seqTM M₁ M₂).step
          (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.symm (ea a)))
          (some ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) :=
        ⟨h₁.steps, by
          rw [initList_seqTM M₁ M₂ (List.map M₁.inputAlphabet.symm (ea a))]
          exact phase1_iter M₁ M₂ h₁.steps
            (initList M₁.tm (List.map M₁.inputAlphabet.symm (ea a)))
            (haltList M₁.tm (List.map M₁.outputAlphabet.symm out₁)) h₁.evals_in_steps⟩
      let e2 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩
          (some ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List Bool).map M₂.inputAlphabet.symm))⟩) :=
        ⟨out₁.length + 1, by
          have hp := transfer1_iter M₁ M₂ out₁ []
          simpa [singleStk₂_nil] using hp⟩
      let e3 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List Bool).map M₂.inputAlphabet.symm))⟩
          (some (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))) :=
        ⟨out₁.length + 1, by
          have hp := transfer2_iter M₁ M₂ out₁.reverse []
          rw [List.length_reverse] at hp
          have hgoal :
              (⟨some (Sum.inr (Sum.inl M₂.tm.main)),
                (M₁.tm.initialState, M₂.tm.initialState, none),
                mkStk M₁ M₂ [] (fun _ => [])
                  (singleStk₂ M₂ ((out₁.reverse.reverse ++ []).map M₂.inputAlphabet.symm))⟩ :
                (seqTM M₁ M₂).Cfg) =
              liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)) := by
            simp only [List.reverse_reverse, List.append_nil]
            rfl
          exact hp.trans (congrArg some hgoal)⟩
      let e4 : EvalsTo (seqTM M₁ M₂).step
          (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))
          (some (haltList (seqTM M₁ M₂) (List.map M₂.outputAlphabet.symm (ec (B (A a)))))) :=
        ⟨h₂.steps, by
          have hp := phase3_iter M₁ M₂ h₂.steps
            (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁))
            (haltList M₂.tm (List.map M₂.outputAlphabet.symm (ec (B (A a))))) h₂.evals_in_steps
          exact hp.trans
            (congrArg some (haltList_seqTM M₁ M₂ (List.map M₂.outputAlphabet.symm (ec (B (A a))))))⟩
      let e12 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e1 e2
      let e123 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e12 e3
      let eAll := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e123 e4
      { toEvalsTo := eAll
        steps_le_m := by
          have hsteps : eAll.steps = h₂.steps + ((out₁.length + 1) + ((out₁.length + 1) + h₁.steps)) :=
            rfl
          rw [hsteps]
          have hout_len : out₁.length ≤ Q.eval (ea a).length := by
            have hbd := output_len_le M₁.tm
              (List.map M₁.inputAlphabet.symm (ea a))
              (List.map M₁.outputAlphabet.symm out₁)
              (M₁.time.eval (ea a).length) h₁
            simp only [List.length_map] at hbd
            simpa [Q, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C] using hbd
          have h1le : h₁.steps ≤ M₁.time.eval (ea a).length := h₁.steps_le_m
          have h2le : h₂.steps ≤ M₂.time.eval (Q.eval (ea a).length) :=
            le_trans h₂.steps_le_m (poly_eval_mono M₂.time hout_len)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp]
          omega } }

end SeqMachine

/- =========================================================================
   Part 2: Guarded runner `runIfSome R` over `Option (List Bool × List Bool)`
   ========================================================================= -/

def optPairEnc : Option (List Bool × List Bool) → List Bool
  | none => []
  | some p => true :: bitEncode p

def runIfSome (R : List Bool × List Bool → Bool) : Option (List Bool × List Bool) → Bool
  | none => false
  | some p => R p

section RunIfSome

private def liftGuardStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt tm.Γ (Option tm.Λ) (Option Bool × tm.σ)
  | .push k f q => .push k (fun s => f s.2) (liftGuardStmt tm q)
  | .peek k f q => .peek k (fun s o => (s.1, f s.2 o)) (liftGuardStmt tm q)
  | .pop k f q => .pop k (fun s o => (s.1, f s.2 o)) (liftGuardStmt tm q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftGuardStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftGuardStmt tm q₁) (liftGuardStmt tm q₂)
  | .goto f => .goto (fun s => some (f s.2))
  | .halt => .halt

private abbrev guardPairTM {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) : FinTM2 where
  K := M.tm.K
  kDecidableEq := M.tm.kDecidableEq
  kFin := M.tm.kFin
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := M.tm.Γ
  Λ := Option M.tm.Λ
  ΛFin := inferInstance
  main := none
  σ := Option Bool × M.tm.σ
  σFin := inferInstance
  initialState := (none, M.tm.initialState)
  Γk₀Fin := M.tm.Γk₀Fin
  m := fun l =>
    match l with
    | none =>
      .pop M.tm.k₀ (fun s o => (o.map M.inputAlphabet, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2))
            (.goto (fun _ => some M.tm.main)))
          (.push M.tm.k₁ (fun _ => M.outputAlphabet.symm false)
            (.load (fun s => (none, s.2)) .halt)))
    | some l' => liftGuardStmt M.tm (M.tm.m l')

private def liftGuardCfg {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (c : M.tm.Cfg) : (guardPairTM M).Cfg :=
  ⟨c.l.map some, (none, c.var), c.stk⟩

private lemma stepAux_liftGuard {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (liftGuardStmt M.tm q) (none, v) S =
      liftGuardCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftGuardStmt, TM2.stepAux]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftGuardStmt, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftGuardStmt, TM2.stepAux]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    simp only [liftGuardStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [liftGuardStmt, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih2 v S
    · simp only [Bool.cond_true]; exact ih1 v S
  | goto f =>
    simp [liftGuardStmt, TM2.stepAux, liftGuardCfg]
  | halt =>
    simp [liftGuardStmt, TM2.stepAux, liftGuardCfg]

private lemma guard_iter {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) :
    ∀ (t : ℕ) (c c' : M.tm.Cfg),
      (flip bind M.tm.step)^[t] (some c) = some c' →
      (flip bind (guardPairTM M).step)^[t] (some (liftGuardCfg M c)) = some (liftGuardCfg M c') := by
  intro t
  induction t with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hnone : ∀ k, (flip bind M.tm.step)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      change (flip bind M.tm.step)^[t] none = some c' at h
      rw [hnone] at h; cases h
    | some lbl =>
      have hstep : flip bind M.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M.tm.m lbl) v S) := rfl
      have hstep' : flip bind (guardPairTM M).step (some (liftGuardCfg M ⟨some lbl, v, S⟩)) =
          some (liftGuardCfg M (TM2.stepAux (M.tm.m lbl) v S)) := by
        change some (TM2.stepAux (liftGuardStmt M.tm (M.tm.m lbl)) (none, v) S) = _
        rw [stepAux_liftGuard]; rfl
      rw [hstep] at h
      rw [hstep']
      exact ih (TM2.stepAux (M.tm.m lbl) v S) c' h

private noncomputable def runIfSomeTM {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) :
    TM2ComputableInPolyTime optPairEnc bitEncode (runIfSome R) where
  tm := guardPairTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time + 1
  outputsFun := fun o => by
    cases o with
    | none =>
      refine ⟨⟨1, ?_⟩, ?_⟩
      · rw [Function.iterate_one]
        change (guardPairTM M).step (initList (guardPairTM M) []) =
          some (haltList (guardPairTM M) [M.outputAlphabet.symm false])
        change some (TM2.stepAux ((guardPairTM M).m none) (none, M.tm.initialState)
          (initList (guardPairTM M) []).stk) = _
        have hk0 : (initList (guardPairTM M) []).stk M.tm.k₀ = [] := by
          simp [initList, guardPairTM]
        simp only [guardPairTM, TM2.stepAux, hk0, List.head?_nil, Option.map_none,
          Option.isSome_none, cond_false, List.tail_nil]
        apply congrArg some
        simp only [haltList]
        congr 1
        funext k
        by_cases hk1 : k = M.tm.k₁
        · subst hk1
          have hinit1 : (initList (guardPairTM M) []).stk M.tm.k₁ = [] := by
            by_cases h01 : M.tm.k₁ = M.tm.k₀
            · rw [h01]; exact hk0
            · simp [initList, guardPairTM, h01]
          have hupd1 : update (initList (guardPairTM M) []).stk M.tm.k₀ [] M.tm.k₁ = [] := by
            by_cases h01 : M.tm.k₁ = M.tm.k₀
            · rw [h01]; simp
            · simp [h01, hinit1]
          simp [hupd1]
        · have hinitk : (initList (guardPairTM M) []).stk k = [] := by
            by_cases h0k : k = M.tm.k₀
            · rw [h0k]; exact hk0
            · simp [initList, guardPairTM, h0k]
          by_cases h0k : k = M.tm.k₀
          · subst h0k; simp [hk1]
          · simp [hk1, h0k, hinitk]
      · simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
    | some p =>
      have hR := M.outputsFun p
      have hstep1 : (guardPairTM M).step
          (initList (guardPairTM M) ((optPairEnc (some p)).map M.inputAlphabet.symm)) =
          some (liftGuardCfg M (initList M.tm ((bitEncode p).map M.inputAlphabet.symm))) := by
        change some (TM2.stepAux ((guardPairTM M).m none) (none, M.tm.initialState)
          (initList (guardPairTM M) ((optPairEnc (some p)).map M.inputAlphabet.symm)).stk) = _
        have hk0 : (initList (guardPairTM M) ((optPairEnc (some p)).map M.inputAlphabet.symm)).stk M.tm.k₀ =
            M.inputAlphabet.symm true :: (bitEncode p).map M.inputAlphabet.symm := by
          simp [initList, guardPairTM, optPairEnc]
        simp only [guardPairTM, TM2.stepAux, hk0, List.head?_cons, Option.map_some,
          Option.isSome_some, cond_true, List.tail_cons]
        apply congrArg some
        simp only [liftGuardCfg, initList, guardPairTM, Option.map_some]
        congr 1
        funext k
        by_cases hk : k = M.tm.k₀
        · subst hk; simp
        · simp [hk]
      have hrun := guard_iter M hR.steps
        (initList M.tm ((bitEncode p).map M.inputAlphabet.symm))
        (haltList M.tm ((bitEncode (R p)).map M.outputAlphabet.symm))
        hR.evals_in_steps
      have hhalt_eq : liftGuardCfg M (haltList M.tm ((bitEncode (R p)).map M.outputAlphabet.symm)) =
          haltList (guardPairTM M) ((bitEncode (runIfSome R (some p))).map M.outputAlphabet.symm) := rfl
      refine ⟨⟨hR.steps + 1, ?_⟩, ?_⟩
      · rw [Function.iterate_succ_apply]
        change (flip bind (guardPairTM M).step)^[hR.steps]
          ((guardPairTM M).step (initList (guardPairTM M) ((optPairEnc (some p)).map M.inputAlphabet.symm))) = _
        rw [hstep1, hrun, hhalt_eq]
        rfl
      · have hlen : (bitEncode p).length ≤ (optPairEnc (some p)).length := by
          simp [optPairEnc]
        have hmono := poly_eval_mono M.time hlen
        have hle := hR.steps_le_m
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        omega

end RunIfSome

/- =========================================================================
   Part 3: Two-stage polynomial length-check & delimiter preprocessor `prep2TM p q`
   ========================================================================= -/

def prep2 (p q : Polynomial ℕ) (xt : List Bool × List Bool) : Option (List Bool × List Bool) :=
  match undelimit xt.2 with
  | none => none
  | some (w, v) =>
    if w.length ≤ p.eval xt.1.length ∧ v.length ≤ q.eval (delimit xt.1 ++ w).length then
      some (delimit xt.1 ++ w, v)
    else
      none

section Prep2Machine

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (z' : List Bool) :
    bitEncode (b :: z') = true :: b :: false :: bitEncode z' := rfl

private lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.cons_append, bitEncode_listBool_cons, ih]

private lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    rw [bitEncode_listBool_cons]
    simp only [List.length_cons, ih]
    omega

private lemma bitEncode_pair_len (x t : List Bool) :
    (bitEncode (x, t)).length = 6 * x.length + 1 + 3 * t.length := by
  change (delimit (bitEncode x) ++ bitEncode t).length = _
  rw [List.length_append, length_delimit, bitEncode_listBool_len, bitEncode_listBool_len]
  omega

private def dbBit (b : Bool) : List Bool := [true, true, true, b, true, false]

private lemma delimit_bitEncode_eq (l : List Bool) :
    delimit (bitEncode l) = l.flatMap dbBit ++ [false] := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    rw [bitEncode_listBool_cons]
    simp only [delimit, List.flatMap_cons, dbBit, List.cons_append, List.nil_append, ih]

private lemma delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons c tl ih =>
    simp only [delimit, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih]

private lemma flatMap_dbBit_delimit (x : List Bool) :
    (x.flatMap (fun c => [true, c])).flatMap dbBit =
      x.flatMap (fun b => dbBit true ++ dbBit b) := by
  induction x with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.append_nil, List.append_assoc, ih]

private lemma undelimit_len_aux : ∀ (m : ℕ) (t w v : List Bool),
    t.length ≤ m → undelimit t = some (w, v) → 2 * w.length + 1 + v.length = t.length := by
  intro m
  induction m with
  | zero =>
    intro t w v ht h
    cases t with
    | nil => simp [undelimit] at h
    | cons _ _ => simp at ht
  | succ m ih =>
    intro t w v ht h
    match t with
    | [] => simp [undelimit] at h
    | false :: rest =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp; omega
    | [true] => simp [undelimit] at h
    | true :: b :: rest =>
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨w', v'⟩, h', heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hlen := ih rest w' v' (by simp at ht; omega) h'
      simp only [List.length_cons] at hlen ⊢
      omega

private lemma undelimit_len (t w v : List Bool) (h : undelimit t = some (w, v)) :
    2 * w.length + 1 + v.length = t.length :=
  undelimit_len_aux t.length t w v le_rfl h

private def coeffsDesc (p : Polynomial ℕ) : ℕ → List ℕ
  | 0 => [p.coeff 0]
  | d + 1 => p.coeff (d + 1) :: coeffsDesc p d

private lemma coeffsDesc_length (p : Polynomial ℕ) (d : ℕ) :
    (coeffsDesc p d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [coeffsDesc, ih]

private def hornerEval (n : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc => hornerEval n cs (acc * n + c)

private lemma hornerEval_coeffsDesc (p : Polynomial ℕ) (n d acc : ℕ) :
    hornerEval n (coeffsDesc p d) acc =
      acc * n ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i := by
  induction d generalizing acc with
  | zero => simp [coeffsDesc, hornerEval]
  | succ d ih =>
    simp only [coeffsDesc, hornerEval]
    rw [ih (acc * n + p.coeff (d + 1)), Finset.sum_range_succ (n := d + 1)]
    ring

private lemma hornerEval_eq_eval (p : Polynomial ℕ) (n : ℕ) :
    hornerEval n (coeffsDesc p p.natDegree) 0 = p.eval n := by
  rw [hornerEval_coeffsDesc, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private lemma hornerEval_le_eval_succ (p : Polynomial ℕ) (n d : ℕ) (hd : d ≤ p.natDegree) :
    ∀ k ≤ d, hornerEval n ((coeffsDesc p d).take k) 0 ≤ p.eval (n + 1) := by
  have htake : ∀ (a : ℕ) (cs : List ℕ), hornerEval n cs a ≤ hornerEval (n + 1) cs a := by
    intro a cs
    induction cs generalizing a with
    | nil => exact le_rfl
    | cons c cs ih =>
      simp only [hornerEval]
      have h1 : hornerEval n cs (a * n + c) ≤ hornerEval n cs (a * (n + 1) + c) := by
        have hmono : ∀ (cs' : List ℕ) (x y : ℕ), x ≤ y → hornerEval n cs' x ≤ hornerEval n cs' y := by
          intro cs'
          induction cs' with
          | nil => intro _ _ h; exact h
          | cons c' rest ih' =>
            intro x y hxy
            exact ih' _ _ (Nat.add_le_add_right (Nat.mul_le_mul_right n hxy) c')
        exact hmono cs _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_add_right n 1)) c)
      exact le_trans h1 (ih (a * (n + 1) + c))
  have hgrow : ∀ (a : ℕ) (cs : List ℕ), a ≤ hornerEval (n + 1) cs a := by
    intro a cs
    induction cs generalizing a with
    | nil => exact le_rfl
    | cons c cs ih =>
      simp only [hornerEval]
      have ha : a ≤ a * (n + 1) + c := by
        have : a * 1 ≤ a * (n + 1) := Nat.mul_le_mul_left a (Nat.succ_pos n)
        omega
      exact le_trans ha (ih _)
  intro k hk
  have hsplit := List.take_append_drop k (coeffsDesc p d)
  have happ : ∀ (l₁ l₂ : List ℕ) (a : ℕ),
      hornerEval (n + 1) (l₁ ++ l₂) a = hornerEval (n + 1) l₂ (hornerEval (n + 1) l₁ a) := by
    intro l₁
    induction l₁ with
    | nil => intro _ _; rfl
    | cons c cs ih => intro l₂ a; exact ih l₂ (a * (n + 1) + c)
  have h1 : hornerEval n ((coeffsDesc p d).take k) 0 ≤ hornerEval (n + 1) ((coeffsDesc p d).take k) 0 :=
    htake 0 _
  have h2 : hornerEval (n + 1) ((coeffsDesc p d).take k) 0 ≤ hornerEval (n + 1) (coeffsDesc p d) 0 := by
    have := hgrow (hornerEval (n + 1) ((coeffsDesc p d).take k) 0) ((coeffsDesc p d).drop k)
    rwa [← happ, hsplit] at this
  have h3 : hornerEval (n + 1) (coeffsDesc p d) 0 ≤ p.eval (n + 1) := by
    rw [hornerEval_coeffsDesc, zero_mul, zero_add, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hd))
  exact le_trans h1 (le_trans h2 h3)

-- 10 stacks (Fin 10), all List Bool
private abbrev qIn : Fin 10 := 0
private abbrev qOut : Fin 10 := 1
private abbrev qXRev : Fin 10 := 2
private abbrev qWRev : Fin 10 := 3
private abbrev qVRev : Fin 10 := 4
private abbrev qTmp : Fin 10 := 5
private abbrev qNCnt : Fin 10 := 6
private abbrev qNTmp : Fin 10 := 7
private abbrev qAcc : Fin 10 := 8
private abbrev qAccTmp : Fin 10 := 9

private abbrev Qσ := Option Bool
private abbrev QΓ (_ : Fin 10) := Bool

private abbrev selPoly (p q : Polynomial ℕ) (isQ : Bool) : Polynomial ℕ :=
  if isQ then q else p

-- Labels: 22 fixed labels + 4 * ((p.natDegree + 1) + (q.natDegree + 1)) Horner labels
private abbrev QLabel (p q : Polynomial ℕ) :=
  Fin 22 ⊕
  ((isQ : Bool) × Fin 4 × Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)

private abbrev lqDecX {p q : Polynomial ℕ} : QLabel p q := Sum.inl 0
private abbrev lqDecT {p q : Polynomial ℕ} : QLabel p q := Sum.inl 1
private abbrev lqDecV {p q : Polynomial ℕ} : QLabel p q := Sum.inl 2
private abbrev lqCmpW {p q : Polynomial ℕ} : QLabel p q := Sum.inl 3
private abbrev lqDrainAccP {p q : Polynomial ℕ} : QLabel p q := Sum.inl 4
private abbrev lqDoubleX {p q : Polynomial ℕ} : QLabel p q := Sum.inl 5
private abbrev lqRestoreW {p q : Polynomial ℕ} : QLabel p q := Sum.inl 6
private abbrev lqMoveN {p q : Polynomial ℕ} : QLabel p q := Sum.inl 7
private abbrev lqCleanN {p q : Polynomial ℕ} : QLabel p q := Sum.inl 8
private abbrev lqCmpV {p q : Polynomial ℕ} : QLabel p q := Sum.inl 9
private abbrev lqDrainAccQ {p q : Polynomial ℕ} : QLabel p q := Sum.inl 10
private abbrev lqRestoreV {p q : Polynomial ℕ} : QLabel p q := Sum.inl 11
private abbrev lqEncV {p q : Polynomial ℕ} : QLabel p q := Sum.inl 12
private abbrev lqEncW {p q : Polynomial ℕ} : QLabel p q := Sum.inl 13
private abbrev lqEncX {p q : Polynomial ℕ} : QLabel p q := Sum.inl 14
private abbrev lqRejIn {p q : Polynomial ℕ} : QLabel p q := Sum.inl 15
private abbrev lqRejX {p q : Polynomial ℕ} : QLabel p q := Sum.inl 16
private abbrev lqRejW {p q : Polynomial ℕ} : QLabel p q := Sum.inl 17
private abbrev lqRejV {p q : Polynomial ℕ} : QLabel p q := Sum.inl 18
private abbrev lqRejTmp {p q : Polynomial ℕ} : QLabel p q := Sum.inl 19
private abbrev lqRejN {p q : Polynomial ℕ} : QLabel p q := Sum.inl 20
private abbrev lqRejAcc {p q : Polynomial ℕ} : QLabel p q := Sum.inl 21

private abbrev lqMulPop {p q : Polynomial ℕ} (isQ : Bool)
    (i : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length) : QLabel p q :=
  Sum.inr ⟨isQ, 0, i⟩
private abbrev lqMulAdd {p q : Polynomial ℕ} (isQ : Bool)
    (i : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length) : QLabel p q :=
  Sum.inr ⟨isQ, 1, i⟩
private abbrev lqMulRes {p q : Polynomial ℕ} (isQ : Bool)
    (i : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length) : QLabel p q :=
  Sum.inr ⟨isQ, 2, i⟩
private abbrev lqMulBack {p q : Polynomial ℕ} (isQ : Bool)
    (i : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length) : QLabel p q :=
  Sum.inr ⟨isQ, 3, i⟩

private def pushTruesStmt {Λ : Type} (k : Fin 10) :
    ℕ → TM2.Stmt QΓ Λ Qσ → TM2.Stmt QΓ Λ Qσ
  | 0, cont => cont
  | n + 1, cont => .push k (fun _ => true) (pushTruesStmt k n cont)

private lemma stepAux_pushTruesStmt {Λ : Type} (k : Fin 10) (n : ℕ)
    (cont : TM2.Stmt QΓ Λ Qσ) (v : Qσ) (S : ∀ _ : Fin 10, List Bool) :
    TM2.stepAux (pushTruesStmt k n cont) v S =
      TM2.stepAux cont v (update S k (List.replicate n true ++ S k)) := by
  induction n generalizing S with
  | zero => simp [pushTruesStmt]
  | succ n ih =>
    simp only [pushTruesStmt, TM2.stepAux]
    rw [ih, Function.update_idem, Function.update_self]
    congr 2
    rw [List.replicate_succ', List.append_assoc]
    rfl

private def mkQStk (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) : ∀ _ : Fin 10, List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
  | ⟨4, _⟩ => s4
  | ⟨5, _⟩ => s5
  | ⟨6, _⟩ => s6
  | ⟨7, _⟩ => s7
  | ⟨8, _⟩ => s8
  | ⟨9, _⟩ => s9

private lemma mkQStk_upd0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qIn t =
      mkQStk t s1 s2 s3 s4 s5 s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qOut t =
      mkQStk s0 t s2 s3 s4 s5 s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qXRev t =
      mkQStk s0 s1 t s3 s4 s5 s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qWRev t =
      mkQStk s0 s1 s2 t s4 s5 s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qVRev t =
      mkQStk s0 s1 s2 s3 t s5 s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qTmp t =
      mkQStk s0 s1 s2 s3 s4 t s6 s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qNCnt t =
      mkQStk s0 s1 s2 s3 s4 s5 t s7 s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qNTmp t =
      mkQStk s0 s1 s2 s3 s4 s5 s6 t s8 s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qAcc t =
      mkQStk s0 s1 s2 s3 s4 s5 s6 s7 t s9 := by
  funext j; fin_cases j <;> rfl
private lemma mkQStk_upd9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t : List Bool) :
    update (mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) qAccTmp t =
      mkQStk s0 s1 s2 s3 s4 s5 s6 s7 s8 t := by
  funext j; fin_cases j <;> rfl

private abbrev prep2TM (p q : Polynomial ℕ) : FinTM2 where
  K := Fin 10
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := qIn
  k₁ := qOut
  Γ := QΓ
  Λ := QLabel p q
  ΛFin := inferInstance
  main := lqDecX
  σ := Qσ
  σFin := inferInstance
  initialState := none
  Γk₀Fin := inferInstance
  m := fun lbl =>
    match lbl with
    | Sum.inl ⟨0, _⟩ => -- lqDecX
      .pop qIn (fun _ o => o)
        (.branch (fun v => v == some true)
          (.pop qIn (fun v _ => v)
            (.pop qIn (fun v _ => v)
              (.pop qIn (fun _ o => o)
                (.pop qIn (fun v _ => v)
                  (.pop qIn (fun v _ => v)
                    (.push qXRev (fun v => v.getD false)
                      (.push qNCnt (fun _ => true)
                        (.goto (fun _ => lqDecX)))))))))
          (.load (fun _ => none) (.goto (fun _ => lqDecT))))
    | Sum.inl ⟨1, _⟩ => -- lqDecT: streaming undelimit directly on bitEncode t
      .pop qIn (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop qIn (fun _ o => o)
            (.pop qIn (fun v _ => v)
              (.branch (fun v => v == some true)
                (.pop qIn (fun _ o => o)
                  (.branch (fun v => v.isSome)
                    (.pop qIn (fun _ o => o)
                      (.pop qIn (fun v _ => v)
                        (.push qWRev (fun v => v.getD false)
                          (.goto (fun _ => lqDecT)))))
                    (.load (fun _ => none) (.goto (fun _ => lqRejIn)))))
                (.load (fun _ => none) (.goto (fun _ => lqDecV))))))
          (.load (fun _ => none) (.goto (fun _ => lqRejIn))))
    | Sum.inl ⟨2, _⟩ => -- lqDecV
      .pop qIn (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop qIn (fun _ o => o)
            (.pop qIn (fun v _ => v)
              (.push qVRev (fun v => v.getD false)
                (.goto (fun _ => lqDecV)))))
          (.load (fun _ => none)
            (.goto (fun _ => lqMulPop false ⟨0, by rw [coeffsDesc_length]; omega⟩))))
    | Sum.inl ⟨3, _⟩ => -- lqCmpW
      .pop qWRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qTmp (fun v => v.getD false)
            (.pop qAcc (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.goto (fun _ => lqCmpW))
                (.load (fun _ => none) (.goto (fun _ => lqRejIn))))))
          (.load (fun _ => none) (.goto (fun _ => lqDrainAccP))))
    | Sum.inl ⟨4, _⟩ => -- lqDrainAccP
      .pop qAcc (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqDrainAccP))
          (.load (fun _ => none) (.goto (fun _ => lqDoubleX))))
    | Sum.inl ⟨5, _⟩ => -- lqDoubleX
      .pop qNCnt (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qNTmp (fun _ => true)
            (.push qNTmp (fun _ => true)
              (.goto (fun _ => lqDoubleX))))
          (.push qNTmp (fun _ => true)
            (.load (fun _ => none) (.goto (fun _ => lqRestoreW)))))
    | Sum.inl ⟨6, _⟩ => -- lqRestoreW
      .pop qTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qWRev (fun v => v.getD false)
            (.push qNTmp (fun _ => true)
              (.goto (fun _ => lqRestoreW))))
          (.load (fun _ => none) (.goto (fun _ => lqMoveN))))
    | Sum.inl ⟨7, _⟩ => -- lqMoveN
      .pop qNTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qNCnt (fun _ => true)
            (.goto (fun _ => lqMoveN)))
          (.load (fun _ => none)
            (.goto (fun _ => lqMulPop true ⟨0, by rw [coeffsDesc_length]; omega⟩))))
    | Sum.inl ⟨8, _⟩ => -- lqCleanN
      .pop qNCnt (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqCleanN))
          (.load (fun _ => none) (.goto (fun _ => lqCmpV))))
    | Sum.inl ⟨9, _⟩ => -- lqCmpV
      .pop qVRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qTmp (fun v => v.getD false)
            (.pop qAcc (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.goto (fun _ => lqCmpV))
                (.load (fun _ => none) (.goto (fun _ => lqRejIn))))))
          (.load (fun _ => none) (.goto (fun _ => lqDrainAccQ))))
    | Sum.inl ⟨10, _⟩ => -- lqDrainAccQ
      .pop qAcc (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqDrainAccQ))
          (.load (fun _ => none) (.goto (fun _ => lqRestoreV))))
    | Sum.inl ⟨11, _⟩ => -- lqRestoreV
      .pop qTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qVRev (fun v => v.getD false)
            (.goto (fun _ => lqRestoreV)))
          (.load (fun _ => none) (.goto (fun _ => lqEncV))))
    | Sum.inl ⟨12, _⟩ => -- lqEncV
      .pop qVRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qOut (fun _ => false)
            (.push qOut (fun v => v.getD false)
              (.push qOut (fun _ => true)
                (.goto (fun _ => lqEncV)))))
          (.push qOut (fun _ => false)
            (.load (fun _ => none) (.goto (fun _ => lqEncW)))))
    | Sum.inl ⟨13, _⟩ => -- lqEncW
      .pop qWRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qOut (fun _ => false)
            (.push qOut (fun _ => true)
              (.push qOut (fun v => v.getD false)
                (.push qOut (fun _ => true)
                  (.push qOut (fun _ => true)
                    (.push qOut (fun _ => true)
                      (.goto (fun _ => lqEncW))))))))
          (.push qOut (fun _ => false)
            (.push qOut (fun _ => true)
              (.push qOut (fun _ => false)
                (.push qOut (fun _ => true)
                  (.push qOut (fun _ => true)
                    (.push qOut (fun _ => true)
                      (.load (fun _ => none) (.goto (fun _ => lqEncX))))))))))
    | Sum.inl ⟨14, _⟩ => -- lqEncX
      .pop qXRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qOut (fun _ => false)
            (.push qOut (fun _ => true)
              (.push qOut (fun v => v.getD false)
                (.push qOut (fun _ => true)
                  (.push qOut (fun _ => true)
                    (.push qOut (fun _ => true)
                      (.push qOut (fun _ => false)
                        (.push qOut (fun _ => true)
                          (.push qOut (fun _ => true)
                            (.push qOut (fun _ => true)
                              (.push qOut (fun _ => true)
                                (.push qOut (fun _ => true)
                                  (.goto (fun _ => lqEncX))))))))))))))
          (.push qOut (fun _ => true)
            (.load (fun _ => none) .halt)))
    | Sum.inl ⟨15, _⟩ => -- lqRejIn
      .pop qIn (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejIn))
          (.load (fun _ => none) (.goto (fun _ => lqRejX))))
    | Sum.inl ⟨16, _⟩ => -- lqRejX
      .pop qXRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejX))
          (.load (fun _ => none) (.goto (fun _ => lqRejW))))
    | Sum.inl ⟨17, _⟩ => -- lqRejW
      .pop qWRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejW))
          (.load (fun _ => none) (.goto (fun _ => lqRejV))))
    | Sum.inl ⟨18, _⟩ => -- lqRejV
      .pop qVRev (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejV))
          (.load (fun _ => none) (.goto (fun _ => lqRejTmp))))
    | Sum.inl ⟨19, _⟩ => -- lqRejTmp
      .pop qTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejTmp))
          (.load (fun _ => none) (.goto (fun _ => lqRejN))))
    | Sum.inl ⟨20, _⟩ => -- lqRejN
      .pop qNCnt (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejN))
          (.load (fun _ => none) (.goto (fun _ => lqRejAcc))))
    | Sum.inl ⟨21, _⟩ => -- lqRejAcc
      .pop qAcc (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqRejAcc))
          (.load (fun _ => none) .halt))
    | Sum.inl ⟨n + 22, h⟩ => absurd h (by omega)
    | Sum.inr ⟨isQ, ⟨0, _⟩, idx⟩ => -- lqMulPop
      .pop qAcc (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.goto (fun _ => lqMulAdd isQ idx))
          (.load (fun _ => none) (.goto (fun _ => lqMulBack isQ idx))))
    | Sum.inr ⟨isQ, ⟨1, _⟩, idx⟩ => -- lqMulAdd
      .pop qNCnt (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qNTmp (fun _ => true)
            (.push qAccTmp (fun _ => true)
              (.goto (fun _ => lqMulAdd isQ idx))))
          (.load (fun _ => none) (.goto (fun _ => lqMulRes isQ idx))))
    | Sum.inr ⟨isQ, ⟨2, _⟩, idx⟩ => -- lqMulRes
      .pop qNTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qNCnt (fun _ => true)
            (.goto (fun _ => lqMulRes isQ idx)))
          (.load (fun _ => none) (.goto (fun _ => lqMulPop isQ idx))))
    | Sum.inr ⟨isQ, ⟨3, _⟩, idx⟩ => -- lqMulBack
      .pop qAccTmp (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push qAcc (fun _ => true)
            (.goto (fun _ => lqMulBack isQ idx)))
          (pushTruesStmt qAcc ((coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree)[idx.val]'idx.isLt)
            (.load (fun _ => none)
              (.goto (fun _ =>
                if h : idx.val + 1 < (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length then
                  lqMulPop isQ ⟨idx.val + 1, h⟩
                else if isQ then lqCleanN else lqCmpW)))))
    | Sum.inr ⟨_, ⟨n + 4, h⟩, _⟩ => absurd h (by omega)

-- Helper combinators for EvalsToInTime
private def evals_step {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {t : ℕ}
    (h1 : f a = some b) (h2 : EvalsToInTime f b c t) : EvalsToInTime f a c (t + 1) :=
  { toEvalsTo := ⟨h2.steps + 1, by
      rw [Function.iterate_succ_apply]
      change (flip bind f)^[h2.steps] (f a) = c
      rw [h1]
      exact h2.evals_in_steps⟩
    steps_le_m := Nat.succ_le_succ h2.steps_le_m }

private def evals_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {t₁ t₂ : ℕ}
    (h1 : EvalsToInTime f a (some b) t₁) (h2 : EvalsToInTime f b c t₂) :
    EvalsToInTime f a c (t₁ + t₂) :=
  { toEvalsTo := EvalsTo.trans f a b c h1.toEvalsTo h2.toEvalsTo
    steps_le_m := by
      have : (EvalsTo.trans f a b c h1.toEvalsTo h2.toEvalsTo).steps = h2.steps + h1.steps := rfl
      rw [this]
      have := h1.steps_le_m
      have := h2.steps_le_m
      omega }

private def evals_mono {σ : Type} {f : σ → Option σ} {a : σ} {c : Option σ} {t₁ t₂ : ℕ}
    (h : EvalsToInTime f a c t₁) (hle : t₁ ≤ t₂) : EvalsToInTime f a c t₂ :=
  { toEvalsTo := h.toEvalsTo
    steps_le_m := le_trans h.steps_le_m hle }

private def evals_cast {σ : Type} {f : σ → Option σ} {a : σ} {c₁ c₂ : Option σ} {t₁ t₂ : ℕ}
    (h : EvalsToInTime f a c₁ t₁) (hc : c₁ = c₂) (ht : t₁ = t₂) : EvalsToInTime f a c₂ t₂ := by
  subst hc; subst ht; exact h

private lemma qcfg_eq {p q : Polynomial ℕ} {l₁ l₂ : Option (QLabel p q)} {v₁ v₂ : Qσ}
    {S₁ S₂ : ∀ _ : Fin 10, List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hS : ∀ j : Fin 10, S₁ j = S₂ j) :
    (⟨l₁, v₁, S₁⟩ : (prep2TM p q).Cfg) = ⟨l₂, v₂, S₂⟩ := by
  subst hl; subst hv
  have : S₁ = S₂ := funext hS
  subst this; rfl

-- Universal reject cleanup chain: drains qIn -> qXRev -> qWRev -> qVRev -> qTmp -> qNCnt -> qAcc -> halt []
private def prep2TM_rejAcc (p q : Polynomial ℕ) :
    ∀ (sAcc : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejAcc, v, mkQStk [] [] [] [] [] [] [] [] sAcc []⟩
        (some (haltList (prep2TM p q) []))
        (sAcc.length + 1) := by
  intro sAcc
  induction sAcc with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejAcc) v _) = _
    simp only [prep2TM, TM2.stepAux, mkQStk, List.head?_nil, Option.isSome_none, cond_false,
      List.tail_nil, mkQStk_upd8]
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk]
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejAcc, v, mkQStk [] [] [] [] [] [] [] [] (b :: tl) []⟩ =
        some ⟨some lqRejAcc, some b, mkQStk [] [] [] [] [] [] [] [] tl []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejAcc) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejN (p q : Polynomial ℕ) (sAcc : List Bool) :
    ∀ (sN : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejN, v, mkQStk [] [] [] [] [] [] sN [] sAcc []⟩
        (some ⟨some lqRejAcc, none, mkQStk [] [] [] [] [] [] [] [] sAcc []⟩)
        (sN.length + 1) := by
  intro sN
  induction sN with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejN) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejN, v, mkQStk [] [] [] [] [] [] (b :: tl) [] sAcc []⟩ =
        some ⟨some lqRejN, some b, mkQStk [] [] [] [] [] [] tl [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejN) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejTmp (p q : Polynomial ℕ) (sN sAcc : List Bool) :
    ∀ (sTmp : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejTmp, v, mkQStk [] [] [] [] [] sTmp sN [] sAcc []⟩
        (some ⟨some lqRejN, none, mkQStk [] [] [] [] [] [] sN [] sAcc []⟩)
        (sTmp.length + 1) := by
  intro sTmp
  induction sTmp with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejTmp) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd5]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejTmp, v, mkQStk [] [] [] [] [] (b :: tl) sN [] sAcc []⟩ =
        some ⟨some lqRejTmp, some b, mkQStk [] [] [] [] [] tl sN [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejTmp) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd5]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejV (p q : Polynomial ℕ) (sTmp sN sAcc : List Bool) :
    ∀ (sV : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejV, v, mkQStk [] [] [] [] sV sTmp sN [] sAcc []⟩
        (some ⟨some lqRejTmp, none, mkQStk [] [] [] [] [] sTmp sN [] sAcc []⟩)
        (sV.length + 1) := by
  intro sV
  induction sV with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejV) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejV, v, mkQStk [] [] [] [] (b :: tl) sTmp sN [] sAcc []⟩ =
        some ⟨some lqRejV, some b, mkQStk [] [] [] [] tl sTmp sN [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejV) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejW (p q : Polynomial ℕ) (sV sTmp sN sAcc : List Bool) :
    ∀ (sW : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejW, v, mkQStk [] [] [] sW sV sTmp sN [] sAcc []⟩
        (some ⟨some lqRejV, none, mkQStk [] [] [] [] sV sTmp sN [] sAcc []⟩)
        (sW.length + 1) := by
  intro sW
  induction sW with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejW) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejW, v, mkQStk [] [] [] (b :: tl) sV sTmp sN [] sAcc []⟩ =
        some ⟨some lqRejW, some b, mkQStk [] [] [] tl sV sTmp sN [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejW) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejX (p q : Polynomial ℕ) (sW sV sTmp sN sAcc : List Bool) :
    ∀ (sX : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejX, v, mkQStk [] [] sX sW sV sTmp sN [] sAcc []⟩
        (some ⟨some lqRejW, none, mkQStk [] [] [] sW sV sTmp sN [] sAcc []⟩)
        (sX.length + 1) := by
  intro sX
  induction sX with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejX) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd2]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejX, v, mkQStk [] [] (b :: tl) sW sV sTmp sN [] sAcc []⟩ =
        some ⟨some lqRejX, some b, mkQStk [] [] tl sW sV sTmp sN [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejX) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd2]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejIn (p q : Polynomial ℕ) (sX sW sV sTmp sN sAcc : List Bool) :
    ∀ (sIn : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRejIn, v, mkQStk sIn [] sX sW sV sTmp sN [] sAcc []⟩
        (some ⟨some lqRejX, none, mkQStk [] [] sX sW sV sTmp sN [] sAcc []⟩)
        (sIn.length + 1) := by
  intro sIn
  induction sIn with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRejIn) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqRejIn, v, mkQStk (b :: tl) [] sX sW sV sTmp sN [] sAcc []⟩ =
        some ⟨some lqRejIn, some b, mkQStk tl [] sX sW sV sTmp sN [] sAcc []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRejIn) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0]; rfl
    exact evals_step hstep (ih (some b))

private def prep2TM_rejAll (p q : Polynomial ℕ)
    (sIn sX sW sV sTmp sN sAcc : List Bool) (v : Qσ) :
    EvalsToInTime (prep2TM p q).step
      ⟨some lqRejIn, v, mkQStk sIn [] sX sW sV sTmp sN [] sAcc []⟩
      (some (haltList (prep2TM p q) []))
      (sIn.length + sX.length + sW.length + sV.length + sTmp.length + sN.length + sAcc.length + 7) := by
  have h1 := prep2TM_rejIn p q sX sW sV sTmp sN sAcc sIn v
  have h2 := prep2TM_rejX p q sW sV sTmp sN sAcc sX none
  have h3 := prep2TM_rejW p q sV sTmp sN sAcc sW none
  have h4 := prep2TM_rejV p q sTmp sN sAcc sV none
  have h5 := prep2TM_rejTmp p q sN sAcc sTmp none
  have h6 := prep2TM_rejN p q sAcc sN none
  have h7 := prep2TM_rejAcc p q sAcc none
  exact evals_cast
    (evals_trans h1 (evals_trans h2 (evals_trans h3 (evals_trans h4 (evals_trans h5 (evals_trans h6 h7))))))
    rfl (by omega)

-- Phase 1: Decode x from `delimit (bitEncode x) ++ rest`
private def prep2TM_decX (p q : Polynomial ℕ) :
    ∀ (x rest xRev : List Bool) (k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqDecX, v, mkQStk (delimit (bitEncode x) ++ rest) [] xRev [] [] [] (List.replicate k true) [] [] []⟩
        (some ⟨some lqDecT, none,
          mkQStk rest [] (x.reverse ++ xRev) [] [] [] (List.replicate (k + x.length) true) [] [] []⟩)
        (x.length + 1) := by
  intro x
  induction x with
  | nil =>
    intro rest xRev k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqDecX) v _) = _
    simp [prep2TM, TM2.stepAux, bitEncode_listBool_nil, delimit, mkQStk, mkQStk_upd0]; rfl
  | cons b tl ih =>
    intro rest xRev k v
    have hstep : (prep2TM p q).step
        ⟨some lqDecX, v, mkQStk (delimit (bitEncode (b :: tl)) ++ rest) [] xRev [] [] [] (List.replicate k true) [] [] []⟩ =
        some ⟨some lqDecX, some b,
          mkQStk (delimit (bitEncode tl) ++ rest) [] (b :: xRev) [] [] [] (List.replicate (k + 1) true) [] [] []⟩ := by
      have hin : delimit (bitEncode (b :: tl)) ++ rest =
          true :: true :: true :: b :: true :: false :: (delimit (bitEncode tl) ++ rest) := by
        simp [bitEncode_listBool_cons, delimit]
      rw [hin]
      change some (TM2.stepAux ((prep2TM p q).m lqDecX) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0, mkQStk_upd2, mkQStk_upd6, List.replicate_succ]; rfl
    have hrest := ih rest (b :: xRev) (k + 1) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk, List.reverse_cons, List.append_assoc]; try omega)

-- Phase 2: Streaming `undelimit t` from `bitEncode t`
private def prep2TM_decT_aux (p q : Polynomial ℕ) (xRev : List Bool) (n : ℕ) :
    ∀ (m : ℕ) (t : List Bool) (_ : t.length ≤ m) (wRev : List Bool) (v : Qσ),
      match undelimit t with
      | none =>
        EvalsToInTime (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode t) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩
          (some (haltList (prep2TM p q) []))
          (t.length + xRev.length + wRev.length + n + 8)
      | some (w, vList) =>
        EvalsToInTime (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode t) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩
          (some ⟨some lqDecV, none,
            mkQStk (bitEncode vList) [] xRev (w.reverse ++ wRev) [] [] (List.replicate n true) [] [] []⟩)
          (t.length + 1) := by
  intro m
  induction m with
  | zero =>
    intro t ht wRev v
    cases t with
    | nil =>
      simp only [undelimit]
      have hstep : (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode ([] : List Bool)) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ =
          some ⟨some lqRejIn, none, mkQStk [] [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqDecT) v _) = _
        simp [prep2TM, TM2.stepAux, bitEncode_listBool_nil, mkQStk, mkQStk_upd0]; rfl
      have hrej := prep2TM_rejAll p q [] xRev wRev [] [] (List.replicate n true) [] none
      exact evals_mono (evals_step hstep hrej) (by simp)
    | cons _ _ => exact absurd ht (by simp)
  | succ m ih =>
    intro t ht wRev v
    match t with
    | [] =>
      simp only [undelimit]
      have hstep : (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode ([] : List Bool)) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ =
          some ⟨some lqRejIn, none, mkQStk [] [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqDecT) v _) = _
        simp [prep2TM, TM2.stepAux, bitEncode_listBool_nil, mkQStk, mkQStk_upd0]; rfl
      have hrej := prep2TM_rejAll p q [] xRev wRev [] [] (List.replicate n true) [] none
      exact evals_mono (evals_step hstep hrej) (by simp)
    | false :: rest =>
      simp only [undelimit, List.reverse_nil, List.nil_append]
      have hstep : (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode (false :: rest)) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ =
          some ⟨some lqDecV, none, mkQStk (bitEncode rest) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ := by
        rw [bitEncode_listBool_cons]
        change some (TM2.stepAux ((prep2TM p q).m lqDecT) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0]; rfl
      exact evals_mono (evals_step hstep (EvalsToInTime.refl _ _)) (by simp)
    | [true] =>
      simp only [undelimit]
      have hstep : (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode [true]) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ =
          some ⟨some lqRejIn, none, mkQStk [] [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ := by
        rw [bitEncode_listBool_cons, bitEncode_listBool_nil]
        change some (TM2.stepAux ((prep2TM p q).m lqDecT) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0]; rfl
      have hrej := prep2TM_rejAll p q [] xRev wRev [] [] (List.replicate n true) [] none
      exact evals_mono (evals_step hstep hrej) (by simp)
    | true :: b :: rest =>
      have hstep : (prep2TM p q).step
          ⟨some lqDecT, v, mkQStk (bitEncode (true :: b :: rest)) [] xRev wRev [] [] (List.replicate n true) [] [] []⟩ =
          some ⟨some lqDecT, some b, mkQStk (bitEncode rest) [] xRev (b :: wRev) [] [] (List.replicate n true) [] [] []⟩ := by
        rw [bitEncode_listBool_cons, bitEncode_listBool_cons]
        change some (TM2.stepAux ((prep2TM p q).m lqDecT) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0, mkQStk_upd3]; rfl
      have hrec := ih rest (by simp at ht; omega) (b :: wRev) (some b)
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        simp only [hu, Option.map_none] at hrec ⊢
        exact evals_mono (evals_step hstep hrec) (by simp; omega)
      | some wv =>
        rcases wv with ⟨w', vList⟩
        simp only [hu, Option.map_some] at hrec ⊢
        refine evals_mono (evals_cast (evals_step hstep hrec) ?_ rfl) (by simp)
        apply congrArg some; apply qcfg_eq rfl rfl
        intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.append_assoc]

private def prep2TM_decT (p q : Polynomial ℕ) (xRev : List Bool) (n : ℕ)
    (t wRev : List Bool) (v : Qσ) :=
  prep2TM_decT_aux p q xRev n t.length t le_rfl wRev v

-- Phase 3: Decode v from `bitEncode v`
private def prep2TM_decV (p q : Polynomial ℕ) (xRev wRev : List Bool) (n : ℕ) :
    ∀ (vList vRev : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqDecV, v, mkQStk (bitEncode vList) [] xRev wRev vRev [] (List.replicate n true) [] [] []⟩
        (some ⟨some (lqMulPop false ⟨0, by rw [coeffsDesc_length]; omega⟩), none,
          mkQStk [] [] xRev wRev (vList.reverse ++ vRev) [] (List.replicate n true) [] [] []⟩)
        (vList.length + 1) := by
  intro vList
  induction vList with
  | nil =>
    intro vRev v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqDecV) v _) = _
    simp [prep2TM, TM2.stepAux, bitEncode_listBool_nil, mkQStk, mkQStk_upd0]; rfl
  | cons b tl ih =>
    intro vRev v
    have hstep : (prep2TM p q).step
        ⟨some lqDecV, v, mkQStk (bitEncode (b :: tl)) [] xRev wRev vRev [] (List.replicate n true) [] [] []⟩ =
        some ⟨some lqDecV, some b, mkQStk (bitEncode tl) [] xRev wRev (b :: vRev) [] (List.replicate n true) [] [] []⟩ := by
      rw [bitEncode_listBool_cons]
      change some (TM2.stepAux ((prep2TM p q).m lqDecV) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd0, mkQStk_upd4]; rfl
    have hrest := ih (b :: vRev) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.append_assoc]

-- Phase 4 & 6b: Parameterized Horner evaluation engine for `selPoly p q isQ`
private def prep2TM_mulAdd (p q : Polynomial ℕ) (isQ : Bool)
    (idx : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)
    (xRev wRev vRev : List Bool) (a : ℕ) :
    ∀ (rem k accT : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulAdd isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate rem true) (List.replicate k true)
            (List.replicate a true) (List.replicate accT true)⟩
        (some ⟨some (lqMulRes isQ idx), none,
          mkQStk [] [] xRev wRev vRev [] [] (List.replicate (k + rem) true)
            (List.replicate a true) (List.replicate (accT + rem) true)⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k accT v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m (lqMulAdd isQ idx)) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6]; rfl
  | succ rem ih =>
    intro k accT v
    have hstep : (prep2TM p q).step
        ⟨some (lqMulAdd isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate (rem + 1) true) (List.replicate k true)
            (List.replicate a true) (List.replicate accT true)⟩ =
        some ⟨some (lqMulAdd isQ idx), some true,
          mkQStk [] [] xRev wRev vRev [] (List.replicate rem true) (List.replicate (k + 1) true)
            (List.replicate a true) (List.replicate (accT + 1) true)⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m (lqMulAdd isQ idx)) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, mkQStk_upd7, mkQStk_upd9, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (accT + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try omega)

private def prep2TM_mulRes (p q : Polynomial ℕ) (isQ : Bool)
    (idx : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)
    (xRev wRev vRev : List Bool) (a accT : ℕ) :
    ∀ (rem k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulRes isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate k true) (List.replicate rem true)
            (List.replicate a true) (List.replicate accT true)⟩
        (some ⟨some (lqMulPop isQ idx), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate (k + rem) true) []
            (List.replicate a true) (List.replicate accT true)⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m (lqMulRes isQ idx)) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd7]; rfl
  | succ rem ih =>
    intro k v
    have hstep : (prep2TM p q).step
        ⟨some (lqMulRes isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate k true) (List.replicate (rem + 1) true)
            (List.replicate a true) (List.replicate accT true)⟩ =
        some ⟨some (lqMulRes isQ idx), some true,
          mkQStk [] [] xRev wRev vRev [] (List.replicate (k + 1) true) (List.replicate rem true)
            (List.replicate a true) (List.replicate accT true)⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m (lqMulRes isQ idx)) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, mkQStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try omega)

private def prep2TM_mulLoop (p q : Polynomial ℕ) (isQ : Bool)
    (idx : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)
    (xRev wRev vRev : List Bool) (n : ℕ) :
    ∀ (a accT : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulPop isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate a true) (List.replicate accT true)⟩
        (some ⟨some (lqMulBack isQ idx), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            [] (List.replicate (accT + a * n) true)⟩)
        (a * (2 * n + 3) + 1) := by
  intro a
  induction a with
  | zero =>
    intro accT v
    simp only [Nat.zero_mul, Nat.add_zero]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m (lqMulPop isQ idx)) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8]; rfl
  | succ a ih =>
    intro accT v
    have hstep : (prep2TM p q).step
        ⟨some (lqMulPop isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate (a + 1) true) (List.replicate accT true)⟩ =
        some ⟨some (lqMulAdd isQ idx), some true,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate a true) (List.replicate accT true)⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m (lqMulPop isQ idx)) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8, List.replicate_succ]; rfl
    have hadd := prep2TM_mulAdd p q isQ idx xRev wRev vRev a n 0 accT (some true)
    have hres := prep2TM_mulRes p q isQ idx xRev wRev vRev a (accT + n) n 0 none
    have hrec := ih (accT + n) none
    simp only [Nat.zero_add, List.replicate_zero] at hadd hres
    have hall := evals_trans (evals_step hstep hadd) (evals_trans hres hrec)
    refine evals_cast hall ?_ (by ring)
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try ring)

private def prep2TM_mulBack (p q : Polynomial ℕ) (isQ : Bool)
    (idx : Fin (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)
    (xRev wRev vRev : List Bool) (n : ℕ) :
    ∀ (rem k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulBack isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate k true) (List.replicate rem true)⟩
        (some ⟨some (if h : idx.val + 1 < (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length
                     then lqMulPop isQ ⟨idx.val + 1, h⟩
                     else if isQ then lqCleanN else lqCmpW), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate ((coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree)[idx.val]'idx.isLt + k + rem) true) []⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m (lqMulBack isQ idx)) v _) = _
    simp only [prep2TM, TM2.stepAux, mkQStk, List.replicate_zero, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil, stepAux_pushTruesStmt]
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, qAcc, qAccTmp]
  | succ rem ih =>
    intro k v
    have hstep : (prep2TM p q).step
        ⟨some (lqMulBack isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate k true) (List.replicate (rem + 1) true)⟩ =
        some ⟨some (lqMulBack isQ idx), some true,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate (k + 1) true) (List.replicate rem true)⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m (lqMulBack isQ idx)) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8, mkQStk_upd9, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try omega)

private def prep2TM_horner (p q : Polynomial ℕ) (isQ : Bool)
    (xRev wRev vRev : List Bool) (n : ℕ) :
    ∀ (rem k : ℕ) (hk : k + rem = (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree).length)
      (hrem : 0 < rem) (v : Qσ),
      let r := selPoly p q isQ
      let acc0 := hornerEval n ((coeffsDesc r r.natDegree).take k) 0
      EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulPop isQ ⟨k, by omega⟩), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) [] (List.replicate acc0 true) []⟩
        (some ⟨some (if isQ then lqCleanN else lqCmpW), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) [] (List.replicate (r.eval n) true) []⟩)
        (rem * (r.eval (n + 1) * (3 * n + 3) + 2)) := by
  intro rem
  induction rem with
  | zero => intro _ _ hrem; omega
  | succ rem ih =>
    intro k hk _ v
    set r := selPoly p q isQ with hr_def
    set cs := coeffsDesc r r.natDegree with hcs_def
    set idx : Fin cs.length := ⟨k, by omega⟩
    let acc0 := hornerEval n (cs.take k) 0
    have hcs_len : cs.length = r.natDegree + 1 := coeffsDesc_length r r.natDegree
    have hacc0_le : acc0 ≤ r.eval (n + 1) :=
      hornerEval_le_eval_succ r n r.natDegree le_rfl k (by omega)
    have hmul := prep2TM_mulLoop p q isQ idx xRev wRev vRev n acc0 0 v
    have hback := prep2TM_mulBack p q isQ idx xRev wRev vRev n (acc0 * n) 0 none
    have hstep_comb : EvalsToInTime (prep2TM p q).step
        ⟨some (lqMulPop isQ idx), v,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) [] (List.replicate acc0 true) []⟩
        (some ⟨some (if h : k + 1 < cs.length then lqMulPop isQ ⟨k + 1, h⟩
                     else if isQ then lqCleanN else lqCmpW), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate n true) []
            (List.replicate (acc0 * n + cs[k]'(by omega)) true) []⟩)
        (r.eval (n + 1) * (3 * n + 3) + 2) := by
      simp only [Nat.zero_add, Nat.add_zero, List.replicate_zero] at hmul hback
      refine evals_mono (evals_cast (evals_trans hmul hback) ?_ rfl) ?_
      · apply congrArg some; apply qcfg_eq rfl rfl
        intro j; fin_cases j <;> (simp [mkQStk, idx, Nat.add_comm]; try rfl)
      · have h1 : acc0 * (2 * n + 3) ≤ r.eval (n + 1) * (2 * n + 3) :=
          Nat.mul_le_mul_right _ hacc0_le
        have h2 : acc0 * n ≤ r.eval (n + 1) * n := Nat.mul_le_mul_right _ hacc0_le
        have h3 : r.eval (n + 1) * (2 * n + 3) + r.eval (n + 1) * n = r.eval (n + 1) * (3 * n + 3) := by ring
        omega
    have htake_succ : cs.take (k + 1) = cs.take k ++ [cs[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hhorner_step : hornerEval n (cs.take (k + 1)) 0 = acc0 * n + cs[k]'(by omega) := by
      rw [htake_succ]
      have happ : ∀ (l₁ l₂ : List ℕ) (a : ℕ), hornerEval n (l₁ ++ l₂) a = hornerEval n l₂ (hornerEval n l₁ a) := by
        intro l₁; induction l₁ with
        | nil => intro _ _; rfl
        | cons c rest ih' => intro l₂ a; exact ih' l₂ (a * n + c)
      rw [happ]; rfl
    cases rem with
    | zero =>
      have hnotlt : ¬(k + 1 < cs.length) := by omega
      have htake_all : cs.take (k + 1) = cs := List.take_of_length_le (by omega)
      have hlast : acc0 * n + cs[k]'(by omega) = r.eval n := by
        rw [← hhorner_step, htake_all, hcs_def, hornerEval_eq_eval]
      simp only [hnotlt, ↓reduceDIte] at hstep_comb
      refine evals_cast hstep_comb ?_ (by ring)
      rw [hlast]
    | succ rem' =>
      have hlt : k + 1 < cs.length := by omega
      simp only [hlt, ↓reduceDIte] at hstep_comb
      have hrec := ih (k + 1) (by omega) (by omega) none
      have hhorner_eq : acc0 * n + cs[k]'(by omega) =
          hornerEval n (List.take (k + 1) (coeffsDesc (selPoly p q isQ) (selPoly p q isQ).natDegree)) 0 :=
        hhorner_step.symm
      have hall := evals_trans (evals_cast hstep_comb (by rw [hhorner_eq]) rfl) hrec
      exact evals_cast hall rfl (by ring)

-- Phase 5: Compare wRev against pAcc (qAcc)
private def prep2TM_cmpW (p q : Polynomial ℕ) (xRev vRev : List Bool) (n : ℕ) :
    ∀ (wRev tmp : List Bool) (a : ℕ) (v : Qσ),
      if wRev.length ≤ a then
        EvalsToInTime (prep2TM p q).step
          ⟨some lqCmpW, v, mkQStk [] [] xRev wRev vRev tmp (List.replicate n true) [] (List.replicate a true) []⟩
          (some ⟨some lqDrainAccP, none,
            mkQStk [] [] xRev [] vRev (wRev.reverse ++ tmp) (List.replicate n true) [] (List.replicate (a - wRev.length) true) []⟩)
          (wRev.length + 1)
      else
        EvalsToInTime (prep2TM p q).step
          ⟨some lqCmpW, v, mkQStk [] [] xRev wRev vRev tmp (List.replicate n true) [] (List.replicate a true) []⟩
          (some (haltList (prep2TM p q) []))
          (xRev.length + 2 * wRev.length + vRev.length + tmp.length + n + 8) := by
  intro wRev
  induction wRev with
  | nil =>
    intro tmp a v
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil, List.nil_append, Nat.sub_zero]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqCmpW) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3]; rfl
  | cons b tl ih =>
    intro tmp a v
    cases a with
    | zero =>
      simp
      have hstep : (prep2TM p q).step
          ⟨some lqCmpW, v, mkQStk [] [] xRev (b :: tl) vRev tmp (List.replicate n true) [] [] []⟩ =
          some ⟨some lqRejIn, none, mkQStk [] [] xRev tl vRev (b :: tmp) (List.replicate n true) [] [] []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqCmpW) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3, mkQStk_upd5, mkQStk_upd8]; rfl
      have hrej := prep2TM_rejAll p q [] xRev tl vRev (b :: tmp) (List.replicate n true) [] none
      exact evals_mono (evals_step hstep hrej) (by simp; omega)
    | succ a =>
      have hstep : (prep2TM p q).step
          ⟨some lqCmpW, v, mkQStk [] [] xRev (b :: tl) vRev tmp (List.replicate n true) [] (List.replicate (a + 1) true) []⟩ =
          some ⟨some lqCmpW, some true,
            mkQStk [] [] xRev tl vRev (b :: tmp) (List.replicate n true) [] (List.replicate a true) []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqCmpW) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3, mkQStk_upd5, mkQStk_upd8, List.replicate_succ]; rfl
      have hrec := ih (b :: tmp) a (some true)
      by_cases hle : tl.length ≤ a
      · have hle' : (b :: tl).length ≤ a + 1 := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        refine evals_cast (evals_step hstep hrec) ?_ rfl
        apply congrArg some; apply qcfg_eq rfl rfl
        intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.append_assoc]
      · have hle' : ¬((b :: tl).length ≤ a + 1) := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        exact evals_mono (evals_step hstep hrec) (by simp; omega)

-- Phase 6a: Drain remaining pAcc, double x-count + 1, restore w & add |w|, move into qNCnt
private def prep2TM_drainAccP (p q : Polynomial ℕ) (xRev vRev tmp : List Bool) (n : ℕ) :
    ∀ (a : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqDrainAccP, v, mkQStk [] [] xRev [] vRev tmp (List.replicate n true) [] (List.replicate a true) []⟩
        (some ⟨some lqDoubleX, none, mkQStk [] [] xRev [] vRev tmp (List.replicate n true) [] [] []⟩)
        (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqDrainAccP) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8]; rfl
  | succ a ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqDrainAccP, v, mkQStk [] [] xRev [] vRev tmp (List.replicate n true) [] (List.replicate (a + 1) true) []⟩ =
        some ⟨some lqDrainAccP, some true, mkQStk [] [] xRev [] vRev tmp (List.replicate n true) [] (List.replicate a true) []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqDrainAccP) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8, List.replicate_succ]; rfl
    exact evals_step hstep (ih (some true))

private def prep2TM_doubleX (p q : Polynomial ℕ) (xRev vRev tmp : List Bool) :
    ∀ (rem k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqDoubleX, v, mkQStk [] [] xRev [] vRev tmp (List.replicate rem true) (List.replicate k true) [] []⟩
        (some ⟨some lqRestoreW, none, mkQStk [] [] xRev [] vRev tmp [] (List.replicate (k + 2 * rem + 1) true) [] []⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqDoubleX) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, mkQStk_upd7, List.replicate_succ]; rfl
  | succ rem ih =>
    intro k v
    have hstep : (prep2TM p q).step
        ⟨some lqDoubleX, v, mkQStk [] [] xRev [] vRev tmp (List.replicate (rem + 1) true) (List.replicate k true) [] []⟩ =
        some ⟨some lqDoubleX, some true, mkQStk [] [] xRev [] vRev tmp (List.replicate rem true) (List.replicate (k + 2) true) [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqDoubleX) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, mkQStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (k + 2) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try omega)

private def prep2TM_restoreW (p q : Polynomial ℕ) (xRev vRev : List Bool) :
    ∀ (tmp wRev : List Bool) (k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRestoreW, v, mkQStk [] [] xRev wRev vRev tmp [] (List.replicate k true) [] []⟩
        (some ⟨some lqMoveN, none,
          mkQStk [] [] xRev (tmp.reverse ++ wRev) vRev [] [] (List.replicate (k + tmp.length) true) [] []⟩)
        (tmp.length + 1) := by
  intro tmp
  induction tmp with
  | nil =>
    intro wRev k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRestoreW) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd5]; rfl
  | cons b tl ih =>
    intro wRev k v
    have hstep : (prep2TM p q).step
        ⟨some lqRestoreW, v, mkQStk [] [] xRev wRev vRev (b :: tl) [] (List.replicate k true) [] []⟩ =
        some ⟨some lqRestoreW, some b, mkQStk [] [] xRev (b :: wRev) vRev tl [] (List.replicate (k + 1) true) [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRestoreW) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3, mkQStk_upd5, mkQStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (b :: wRev) (k + 1) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk, List.reverse_cons, List.append_assoc]; try omega)

private def prep2TM_moveN (p q : Polynomial ℕ) (xRev wRev vRev : List Bool) :
    ∀ (rem k : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqMoveN, v, mkQStk [] [] xRev wRev vRev [] (List.replicate k true) (List.replicate rem true) [] []⟩
        (some ⟨some (lqMulPop true ⟨0, by rw [coeffsDesc_length]; omega⟩), none,
          mkQStk [] [] xRev wRev vRev [] (List.replicate (k + rem) true) [] [] []⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqMoveN) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd7]; rfl
  | succ rem ih =>
    intro k v
    have hstep : (prep2TM p q).step
        ⟨some lqMoveN, v, mkQStk [] [] xRev wRev vRev [] (List.replicate k true) (List.replicate (rem + 1) true) [] []⟩ =
        some ⟨some lqMoveN, some true, mkQStk [] [] xRev wRev vRev [] (List.replicate (k + 1) true) (List.replicate rem true) [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqMoveN) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, mkQStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkQStk]; try omega)

private def prep2TM_cleanN (p q : Polynomial ℕ) (xRev wRev vRev : List Bool) (a : ℕ) :
    ∀ (rem : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqCleanN, v, mkQStk [] [] xRev wRev vRev [] (List.replicate rem true) [] (List.replicate a true) []⟩
        (some ⟨some lqCmpV, none, mkQStk [] [] xRev wRev vRev [] [] [] (List.replicate a true) []⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqCleanN) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6]; rfl
  | succ rem ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqCleanN, v, mkQStk [] [] xRev wRev vRev [] (List.replicate (rem + 1) true) [] (List.replicate a true) []⟩ =
        some ⟨some lqCleanN, some true, mkQStk [] [] xRev wRev vRev [] (List.replicate rem true) [] (List.replicate a true) []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqCleanN) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd6, List.replicate_succ]; rfl
    exact evals_step hstep (ih (some true))

-- Phase 7: Compare vRev against qAcc
private def prep2TM_cmpV (p q : Polynomial ℕ) (xRev wRev : List Bool) :
    ∀ (vRev tmp : List Bool) (a : ℕ) (v : Qσ),
      if vRev.length ≤ a then
        EvalsToInTime (prep2TM p q).step
          ⟨some lqCmpV, v, mkQStk [] [] xRev wRev vRev tmp [] [] (List.replicate a true) []⟩
          (some ⟨some lqDrainAccQ, none,
            mkQStk [] [] xRev wRev [] (vRev.reverse ++ tmp) [] [] (List.replicate (a - vRev.length) true) []⟩)
          (vRev.length + 1)
      else
        EvalsToInTime (prep2TM p q).step
          ⟨some lqCmpV, v, mkQStk [] [] xRev wRev vRev tmp [] [] (List.replicate a true) []⟩
          (some (haltList (prep2TM p q) []))
          (xRev.length + wRev.length + 2 * vRev.length + tmp.length + 8) := by
  intro vRev
  induction vRev with
  | nil =>
    intro tmp a v
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil, List.nil_append, Nat.sub_zero]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqCmpV) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4]; rfl
  | cons b tl ih =>
    intro tmp a v
    cases a with
    | zero =>
      simp
      have hstep : (prep2TM p q).step
          ⟨some lqCmpV, v, mkQStk [] [] xRev wRev (b :: tl) tmp [] [] [] []⟩ =
          some ⟨some lqRejIn, none, mkQStk [] [] xRev wRev tl (b :: tmp) [] [] [] []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqCmpV) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4, mkQStk_upd5, mkQStk_upd8]; rfl
      have hrej := prep2TM_rejAll p q [] xRev wRev tl (b :: tmp) [] [] none
      exact evals_mono (evals_step hstep hrej) (by simp; omega)
    | succ a =>
      have hstep : (prep2TM p q).step
          ⟨some lqCmpV, v, mkQStk [] [] xRev wRev (b :: tl) tmp [] [] (List.replicate (a + 1) true) []⟩ =
          some ⟨some lqCmpV, some true,
            mkQStk [] [] xRev wRev tl (b :: tmp) [] [] (List.replicate a true) []⟩ := by
        change some (TM2.stepAux ((prep2TM p q).m lqCmpV) v _) = _
        simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4, mkQStk_upd5, mkQStk_upd8, List.replicate_succ]; rfl
      have hrec := ih (b :: tmp) a (some true)
      by_cases hle : tl.length ≤ a
      · have hle' : (b :: tl).length ≤ a + 1 := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        refine evals_cast (evals_step hstep hrec) ?_ rfl
        apply congrArg some; apply qcfg_eq rfl rfl
        intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.append_assoc]
      · have hle' : ¬((b :: tl).length ≤ a + 1) := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        exact evals_mono (evals_step hstep hrec) (by simp; omega)

private def prep2TM_drainAccQ (p q : Polynomial ℕ) (xRev wRev tmp : List Bool) :
    ∀ (a : ℕ) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqDrainAccQ, v, mkQStk [] [] xRev wRev [] tmp [] [] (List.replicate a true) []⟩
        (some ⟨some lqRestoreV, none, mkQStk [] [] xRev wRev [] tmp [] [] [] []⟩)
        (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqDrainAccQ) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8]; rfl
  | succ a ih =>
    intro v
    have hstep : (prep2TM p q).step
        ⟨some lqDrainAccQ, v, mkQStk [] [] xRev wRev [] tmp [] [] (List.replicate (a + 1) true) []⟩ =
        some ⟨some lqDrainAccQ, some true, mkQStk [] [] xRev wRev [] tmp [] [] (List.replicate a true) []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqDrainAccQ) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd8, List.replicate_succ]; rfl
    exact evals_step hstep (ih (some true))

private def prep2TM_restoreV (p q : Polynomial ℕ) (xRev wRev : List Bool) :
    ∀ (tmp vRev : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqRestoreV, v, mkQStk [] [] xRev wRev vRev tmp [] [] [] []⟩
        (some ⟨some lqEncV, none, mkQStk [] [] xRev wRev (tmp.reverse ++ vRev) [] [] [] [] []⟩)
        (tmp.length + 1) := by
  intro tmp
  induction tmp with
  | nil =>
    intro vRev v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqRestoreV) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd5]; rfl
  | cons b tl ih =>
    intro vRev v
    have hstep : (prep2TM p q).step
        ⟨some lqRestoreV, v, mkQStk [] [] xRev wRev vRev (b :: tl) [] [] [] []⟩ =
        some ⟨some lqRestoreV, some b, mkQStk [] [] xRev wRev (b :: vRev) tl [] [] [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqRestoreV) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4, mkQStk_upd5]; rfl
    have hrest := ih (b :: vRev) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.append_assoc]

-- Phase 8: Output `optPairEnc (some (delimit x ++ w, v))`
private def prep2TM_encV (p q : Polynomial ℕ) (xRev wRev : List Bool) :
    ∀ (vRev accOut : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqEncV, v, mkQStk [] accOut xRev wRev vRev [] [] [] [] []⟩
        (some ⟨some lqEncW, none,
          mkQStk [] (false :: bitEncode vRev.reverse ++ accOut) xRev wRev [] [] [] [] [] []⟩)
        (vRev.length + 1) := by
  intro vRev
  induction vRev with
  | nil =>
    intro accOut v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqEncV) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4, mkQStk_upd1, bitEncode_listBool_nil]; rfl
  | cons b tl ih =>
    intro accOut v
    have hstep : (prep2TM p q).step
        ⟨some lqEncV, v, mkQStk [] accOut xRev wRev (b :: tl) [] [] [] [] []⟩ =
        some ⟨some lqEncV, some b, mkQStk [] (true :: b :: false :: accOut) xRev wRev tl [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqEncV) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd4, mkQStk_upd1]; rfl
    have hrest := ih (true :: b :: false :: accOut) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, bitEncode_listBool_append,
      bitEncode_listBool_cons, bitEncode_listBool_nil, List.append_assoc]

private def prep2TM_encW (p q : Polynomial ℕ) (xRev : List Bool) :
    ∀ (wRev accOut : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqEncW, v, mkQStk [] accOut xRev wRev [] [] [] [] [] []⟩
        (some ⟨some lqEncX, none,
          mkQStk [] (dbBit false ++ wRev.reverse.flatMap dbBit ++ accOut) xRev [] [] [] [] [] [] []⟩)
        (wRev.length + 1) := by
  intro wRev
  induction wRev with
  | nil =>
    intro accOut v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqEncW) v _) = _
    simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3, mkQStk_upd1, dbBit]; rfl
  | cons b tl ih =>
    intro accOut v
    have hstep : (prep2TM p q).step
        ⟨some lqEncW, v, mkQStk [] accOut xRev (b :: tl) [] [] [] [] [] []⟩ =
        some ⟨some lqEncW, some b, mkQStk [] (dbBit b ++ accOut) xRev tl [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqEncW) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd3, mkQStk_upd1, dbBit]; rfl
    have hrest := ih (dbBit b ++ accOut) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, List.reverse_cons, List.flatMap_append, List.append_assoc]

private def prep2TM_encX (p q : Polynomial ℕ) :
    ∀ (xRev accOut : List Bool) (v : Qσ),
      EvalsToInTime (prep2TM p q).step
        ⟨some lqEncX, v, mkQStk [] accOut xRev [] [] [] [] [] [] []⟩
        (some (haltList (prep2TM p q)
          (true :: (xRev.reverse.flatMap (fun b => dbBit true ++ dbBit b) ++ accOut))))
        (xRev.length + 1) := by
  intro xRev
  induction xRev with
  | nil =>
    intro accOut v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prep2TM p q).m lqEncX) v _) = _
    simp only [prep2TM, TM2.stepAux, mkQStk, List.head?_nil, Option.isSome_none, cond_false,
      List.tail_nil, mkQStk_upd2, mkQStk_upd1]
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkQStk, qOut]
  | cons b tl ih =>
    intro accOut v
    have hstep : (prep2TM p q).step
        ⟨some lqEncX, v, mkQStk [] accOut (b :: tl) [] [] [] [] [] [] []⟩ =
        some ⟨some lqEncX, some b,
          mkQStk [] ((dbBit true ++ dbBit b) ++ accOut) tl [] [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((prep2TM p q).m lqEncX) v _) = _
      simp [prep2TM, TM2.stepAux, mkQStk, mkQStk_upd2, mkQStk_upd1, dbBit]; rfl
    have hrest := ih ((dbBit true ++ dbBit b) ++ accOut) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some; apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

theorem isPolyTime_prep2 (p q : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime bitEncode optPairEnc (prep2 p q)) := by
  let p1 : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let q1 : Polynomial ℕ := q.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
  let dp := p.natDegree + 1
  let dq := q.natDegree + 1
  let timePoly : Polynomial ℕ :=
    Polynomial.C 50 + Polynomial.C 30 * Polynomial.X +
    Polynomial.C dp * (p1 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C 2) +
    Polynomial.C dq * (q1 * (Polynomial.C 9 * Polynomial.X + Polynomial.C 6) + Polynomial.C 2) +
    p1 + q1
  refine ⟨{
    tm := prep2TM p q
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun xt => ?_ }⟩
  rcases xt with ⟨x, t⟩
  set L := (bitEncode (x, t)).length with hL_def
  have hL_eq : L = 6 * x.length + 1 + 3 * t.length := bitEncode_pair_len x t
  have hx_le : x.length ≤ L := by omega
  have ht_le : t.length ≤ L := by omega
  have hinit_map : List.map (Equiv.refl Bool).invFun (bitEncode (x, t)) = bitEncode (x, t) :=
    List.map_id _
  have hhalt_map : List.map (Equiv.refl Bool).invFun (optPairEnc (prep2 p q (x, t))) =
      optPairEnc (prep2 p q (x, t)) := List.map_id _
  change EvalsToInTime (prep2TM p q).step
    (initList (prep2TM p q) (List.map (Equiv.refl Bool).invFun (bitEncode (x, t))))
    (some (haltList (prep2TM p q) (List.map (Equiv.refl Bool).invFun (optPairEnc (prep2 p q (x, t))))))
    (timePoly.eval L)
  rw [hinit_map, hhalt_map]
  have hinit_eq : initList (prep2TM p q) (bitEncode (x, t)) =
      ⟨some lqDecX, none, mkQStk (delimit (bitEncode x) ++ bitEncode t) [] [] [] [] [] [] [] [] []⟩ := by
    apply qcfg_eq rfl rfl
    intro j; fin_cases j <;> rfl
  rw [hinit_eq]
  have htime_eval : timePoly.eval L =
      50 + 30 * L + dp * (p1.eval L * (3 * L + 3) + 2) +
        dq * (q1.eval L * (9 * L + 6) + 2) + p1.eval L + q1.eval L := by
    simp [timePoly]
  have h1 := prep2TM_decX p q x (bitEncode t) [] 0 none
  simp only [List.append_nil, Nat.zero_add, List.replicate_zero] at h1
  have h2 := prep2TM_decT p q x.reverse x.length t [] none
  cases hu : undelimit t with
  | none =>
    simp only [hu] at h2
    have hprep : prep2 p q (x, t) = none := by simp [prep2, hu]
    rw [hprep, optPairEnc]
    refine evals_mono (evals_trans h1 h2) ?_
    rw [htime_eval]; simp only [List.length_reverse, List.length_nil]; omega
  | some wv =>
    rcases wv with ⟨w, v⟩
    simp only [hu, List.append_nil] at h2
    have hwv_len : 2 * w.length + 1 + v.length = t.length := undelimit_len t w v hu
    have hw_le : w.length ≤ L := by omega
    have hv_le : v.length ≤ L := by omega
    have h3 := prep2TM_decV p q x.reverse w.reverse x.length v [] none
    simp only [List.append_nil] at h3
    have h4 := prep2TM_horner p q false x.reverse w.reverse v.reverse x.length
      (coeffsDesc p p.natDegree).length 0 (by simp [selPoly]) (by rw [coeffsDesc_length]; omega) none
    simp only [selPoly, Bool.false_eq_true, ↓reduceIte, List.take_zero, hornerEval, List.replicate_zero] at h4
    have h1234 := evals_trans (evals_trans (evals_trans h1 h2) h3) h4
    -- Polynomial bounds for p
    have hp_le : p.eval x.length ≤ p1.eval L := by
      dsimp [p1]; rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact poly_eval_mono p (by omega)
    have hp1_le : p.eval (x.length + 1) ≤ p1.eval L := by
      dsimp [p1]; rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact poly_eval_mono p (by omega)
    have hhornerP_le : (coeffsDesc p p.natDegree).length * (p.eval (x.length + 1) * (3 * x.length + 3) + 2) ≤
        dp * (p1.eval L * (3 * L + 3) + 2) := by
      rw [coeffsDesc_length]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul hp1_le (by omega : 3 * x.length + 3 ≤ 3 * L + 3)
      omega
    -- Phase 5: compare w.length ≤ p.eval x.length
    have hcmpW := prep2TM_cmpW p q x.reverse v.reverse x.length w.reverse [] (p.eval x.length) none
    by_cases hleW : w.length ≤ p.eval x.length
    · simp only [List.length_reverse, hleW, ↓reduceIte, List.append_nil, List.reverse_reverse] at hcmpW
      have h5 := prep2TM_drainAccP p q x.reverse v.reverse w x.length (p.eval x.length - w.length) none
      have h6 := prep2TM_doubleX p q x.reverse v.reverse w x.length 0 none
      simp only [Nat.zero_add, List.replicate_zero] at h6
      have h7 := prep2TM_restoreW p q x.reverse v.reverse w [] (2 * x.length + 1) none
      simp only [List.append_nil] at h7
      set nZ := 2 * x.length + 1 + w.length with hnZ_def
      have hnZ_eq : (delimit x ++ w).length = nZ := by
        rw [List.length_append, length_delimit]
      have h8 := prep2TM_moveN p q x.reverse w.reverse v.reverse nZ 0 none
      simp only [Nat.zero_add, List.replicate_zero] at h8
      have h9 := prep2TM_horner p q true x.reverse w.reverse v.reverse nZ
        (coeffsDesc q q.natDegree).length 0 (by simp [selPoly]) (by rw [coeffsDesc_length]; omega) none
      simp only [selPoly, ↓reduceIte, List.take_zero, hornerEval, List.replicate_zero] at h9
      have h10 := prep2TM_cleanN p q x.reverse w.reverse v.reverse (q.eval nZ) nZ none
      have hmid := evals_trans h1234 (evals_trans hcmpW (evals_trans h5
        (evals_trans h6 (evals_trans h7 (evals_trans h8 (evals_trans h9 h10))))))
      -- Polynomial bounds for q
      have hq_le : q.eval nZ ≤ q1.eval L := by
        dsimp [q1]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact poly_eval_mono q (by omega)
      have hq1_le : q.eval (nZ + 1) ≤ q1.eval L := by
        dsimp [q1]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact poly_eval_mono q (by omega)
      have hhornerQ_le : (coeffsDesc q q.natDegree).length * (q.eval (nZ + 1) * (3 * nZ + 3) + 2) ≤
          dq * (q1.eval L * (9 * L + 6) + 2) := by
        rw [coeffsDesc_length]
        apply Nat.mul_le_mul_left
        have := Nat.mul_le_mul hq1_le (by omega : 3 * nZ + 3 ≤ 9 * L + 6)
        omega
      -- Phase 7: compare v.length ≤ q.eval nZ
      have hcmpV := prep2TM_cmpV p q x.reverse w.reverse v.reverse [] (q.eval nZ) none
      by_cases hleV : v.length ≤ q.eval (delimit x ++ w).length
      · have hleV' : v.length ≤ q.eval nZ := by simpa [hnZ_eq] using hleV
        simp only [List.length_reverse, hleV', ↓reduceIte, List.append_nil, List.reverse_reverse] at hcmpV
        have hprep : prep2 p q (x, t) = some (delimit x ++ w, v) := by
          simp only [prep2, hu, hleW, hleV, and_self, ↓reduceIte]
        rw [hprep]
        have h11 := prep2TM_drainAccQ p q x.reverse w.reverse v (q.eval nZ - v.length) none
        have h12 := prep2TM_restoreV p q x.reverse w.reverse v [] none
        simp only [List.append_nil] at h12
        have h13 := prep2TM_encV p q x.reverse w.reverse v.reverse [] none
        simp only [List.reverse_reverse, List.append_nil] at h13
        have h14 := prep2TM_encW p q x.reverse w.reverse (false :: bitEncode v) none
        simp only [List.reverse_reverse] at h14
        have h15 := prep2TM_encX p q x.reverse (dbBit false ++ w.flatMap dbBit ++ (false :: bitEncode v)) none
        simp only [List.reverse_reverse] at h15
        have hall := evals_trans hmid (evals_trans hcmpV (evals_trans h11
          (evals_trans h12 (evals_trans h13 (evals_trans h14 h15)))))
        have hhalt_eq : haltList (prep2TM p q)
            (true :: (x.flatMap (fun b => dbBit true ++ dbBit b) ++
              (dbBit false ++ w.flatMap dbBit ++ (false :: bitEncode v)))) =
            haltList (prep2TM p q) (optPairEnc (some (delimit x ++ w, v))) := by
          congr 1
          change true :: _ = true :: (delimit (bitEncode (delimit x ++ w)) ++ bitEncode v)
          congr 1
          rw [delimit_bitEncode_eq, List.flatMap_append, delimit_eq_flatMap, List.flatMap_append,
            flatMap_dbBit_delimit]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc, List.cons_append, List.nil_append]
        refine evals_mono (evals_cast hall (by rw [hhalt_eq]) rfl) ?_
        rw [htime_eval]
        simp only [List.length_reverse]
        omega
      · have hleV' : ¬(v.length ≤ q.eval nZ) := by simpa [hnZ_eq] using hleV
        simp only [List.length_reverse, hleV', ↓reduceIte] at hcmpV
        have hprep : prep2 p q (x, t) = none := by
          simp only [prep2, hu, hleW, hleV, and_false, ↓reduceIte]
        rw [hprep, optPairEnc]
        refine evals_mono (evals_trans hmid hcmpV) ?_
        rw [htime_eval]
        simp only [List.length_nil]
        omega
    · simp only [List.length_reverse, hleW, ↓reduceIte] at hcmpW
      have hprep : prep2 p q (x, t) = none := by
        simp only [prep2, hu, hleW, false_and, ↓reduceIte]
      rw [hprep, optPairEnc]
      refine evals_mono (evals_trans h1234 hcmpW) ?_
      rw [htime_eval]
      simp only [List.length_nil]
      omega

end Prep2Machine

end NPneCoNPR5H2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R5.H2 := by
  rintro p q R ⟨M⟩
  obtain ⟨M₁⟩ := NPneCoNPR5H2.isPolyTime_prep2 p q
  have M₂ := NPneCoNPR5H2.runIfSomeTM M
  have hcomp : ComplexityTheory.IsPolyTime (NPneCoNPR5H2.runIfSome R ∘ NPneCoNPR5H2.prep2 p q) :=
    ⟨NPneCoNPR5H2.seqComp M₁ M₂⟩
  have hfun : (NPneCoNPR5H2.runIfSome R ∘ NPneCoNPR5H2.prep2 p q) =
      (fun xt : List Bool × List Bool =>
        match BitstringEncoding.undelimit xt.2 with
        | none => false
        | some (w, v) =>
          decide (w.length ≤ p.eval xt.1.length) &&
          decide (v.length ≤ q.eval (BitstringEncoding.delimit xt.1 ++ w).length) &&
          R (BitstringEncoding.delimit xt.1 ++ w, v)) := by
    funext ⟨x, t⟩
    simp only [Function.comp_apply, NPneCoNPR5H2.prep2]
    cases BitstringEncoding.undelimit t with
    | none => rfl
    | some wv =>
      rcases wv with ⟨w, v⟩
      by_cases hw : w.length ≤ p.eval x.length <;>
        by_cases hv : v.length ≤ q.eval (BitstringEncoding.delimit x ++ w).length <;>
        simp only [hw, hv, and_self, and_false, false_and, ↓reduceIte, decide_true, decide_false,
          Bool.true_and, Bool.false_and, NPneCoNPR5H2.runIfSome]
  rwa [hfun] at hcomp
