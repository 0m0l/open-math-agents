import OMAReductions.R_ComplexityTheory_P_ne_NP_R16

-- Reused by lts-wiki: OMA.R_ComplexityTheory_P_ne_NP_R16.H1 states the same proposition as OMA.R_ComplexityTheory_P_ne_NP_R9.H2,
-- solved in proofs/ComplexityTheory.P_ne_NP.R9.H2.lean (LTS 206d68f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/206d68f0fa01cde81cf4654a85eaff998c3ef420/proofs/ComplexityTheory.P_ne_NP.R9.H2.lean (via LTS Wiki)

-- Credit: @longvvy

/-!
# Proof of `ComplexityTheory.P_ne_NP.R9.H2`

Given any polynomial `p : Polynomial ℕ` and any polynomial-time decider `D : List Bool → Bool`,
we prove that
`fun xw : List Bool × List Bool => decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2)`
is polynomial-time computable (`ComplexityTheory.IsPolyTime`).

## Proof structure
1. **Sequential composition (`seqComp`)**: Polynomial-time `FinTM2` machines with intermediate
   alphabet `Bool` compose in polynomial time.
2. **Guarded negated runner (`runIfNonemptyTM`)**: Wraps any `TM2ComputableInPolyTime` machine for
   `D` by adding a single entry state `none` that peeks the input stack: if empty (`[]`) it pushes
   the negated `false` symbol and halts; if nonempty (`b :: z'`) it pops the 3-bit encoding of `b`
   and jumps into `D` with flipped output alphabet, yielding `runIfNonempty D`.
3. **Polynomial length-check & delimiter preprocessor (`prepTM`)**: A 9-stack `FinTM2` decodes
   `bitEncode (x, w)`, evaluates `p.eval x.length` via Horner's rule, compares `w.length` against
   `p.eval x.length`, and outputs `[]` if `w.length > p.eval x.length` or
   `true :: (delimit x ++ w)` if `w.length ≤ p.eval x.length`.
4. **Assembly**: `seqComp` on `prepTM p` and `runIfNonemptyTM M` computes the exact target function.
-/

namespace PneNPR9H2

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
   Part 2: Guarded negated decider `runIfNonempty D`
   ========================================================================= -/

def runIfNonempty (D : List Bool → Bool) : List Bool → Bool
  | [] => false
  | _ :: z' => !D z'

section RunIfNonempty

private def boolNotEquiv : Bool ≃ Bool where
  toFun := fun b => !b
  invFun := fun b => !b
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def liftGuardStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt tm.Γ (Option tm.Λ) (Option Bool × tm.σ)
  | .push k f q => .push k (fun s => f s.2) (liftGuardStmt tm q)
  | .peek k f q => .peek k (fun s o => (s.1, f s.2 o)) (liftGuardStmt tm q)
  | .pop k f q => .pop k (fun s o => (s.1, f s.2 o)) (liftGuardStmt tm q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftGuardStmt tm q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftGuardStmt tm q₁) (liftGuardStmt tm q₂)
  | .goto f => .goto (fun s => some (f s.2))
  | .halt => .halt

private abbrev guardTM {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode D) : FinTM2 where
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
          (.pop M.tm.k₀ (fun s _ => s)
            (.pop M.tm.k₀ (fun s _ => (none, s.2))
              (.goto (fun _ => some M.tm.main))))
          (.push M.tm.k₁ (fun _ => M.outputAlphabet.symm true)
            (.load (fun s => (none, s.2)) .halt)))
    | some l' => liftGuardStmt M.tm (M.tm.m l')

private def liftGuardCfg {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode D) (c : M.tm.Cfg) : (guardTM M).Cfg :=
  ⟨c.l.map some, (none, c.var), c.stk⟩

private lemma stepAux_liftGuard {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode D)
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

private lemma guard_iter {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode D) :
    ∀ (t : ℕ) (c c' : M.tm.Cfg),
      (flip bind M.tm.step)^[t] (some c) = some c' →
      (flip bind (guardTM M).step)^[t] (some (liftGuardCfg M c)) = some (liftGuardCfg M c') := by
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
      have hstep' : flip bind (guardTM M).step (some (liftGuardCfg M ⟨some lbl, v, S⟩)) =
          some (liftGuardCfg M (TM2.stepAux (M.tm.m lbl) v S)) := by
        change some (TM2.stepAux (liftGuardStmt M.tm (M.tm.m lbl)) (none, v) S) = _
        rw [stepAux_liftGuard]; rfl
      rw [hstep] at h
      rw [hstep']
      exact ih (TM2.stepAux (M.tm.m lbl) v S) c' h

private lemma bitEncode_listBool_cons (b : Bool) (z' : List Bool) :
    bitEncode (b :: z') = true :: b :: false :: bitEncode z' := rfl

private lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_len_le (b : Bool) (z' : List Bool) :
    (bitEncode z').length ≤ (bitEncode (b :: z')).length := by
  rw [bitEncode_listBool_cons]; simp; omega

private noncomputable def runIfNonemptyTM {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode D) :
    TM2ComputableInPolyTime bitEncode bitEncode (runIfNonempty D) where
  tm := guardTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet.trans boolNotEquiv
  time := M.time + 1
  outputsFun := fun z => by
    cases z with
    | nil =>
      refine ⟨⟨1, ?_⟩, ?_⟩
      · rw [Function.iterate_one]
        change (guardTM M).step (initList (guardTM M) []) =
          some (haltList (guardTM M) [M.outputAlphabet.symm true])
        change some (TM2.stepAux ((guardTM M).m none) (none, M.tm.initialState)
          (initList (guardTM M) []).stk) = _
        have hk0 : (initList (guardTM M) []).stk M.tm.k₀ = [] := by
          simp [initList, guardTM]
        simp only [guardTM, TM2.stepAux, hk0, List.head?_nil, Option.map_none,
          Option.isSome_none, cond_false, List.tail_nil]
        apply congrArg some
        simp only [haltList]
        congr 1
        funext k
        by_cases hk1 : k = M.tm.k₁
        · subst hk1
          have hinit1 : (initList (guardTM M) []).stk M.tm.k₁ = [] := by
            by_cases h01 : M.tm.k₁ = M.tm.k₀
            · rw [h01]; exact hk0
            · simp [initList, guardTM, h01]
          have hupd1 : update (initList (guardTM M) []).stk M.tm.k₀ [] M.tm.k₁ = [] := by
            by_cases h01 : M.tm.k₁ = M.tm.k₀
            · rw [h01]; simp
            · simp [h01, hinit1]
          simp [hupd1]
        · have hinitk : (initList (guardTM M) []).stk k = [] := by
            by_cases h0k : k = M.tm.k₀
            · rw [h0k]; exact hk0
            · simp [initList, guardTM, h0k]
          by_cases h0k : k = M.tm.k₀
          · subst h0k; simp [hk1]
          · simp [hk1, h0k, hinitk]
      · simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
    | cons b z' =>
      have hD := M.outputsFun z'
      have hstep1 : (guardTM M).step
          (initList (guardTM M) ((bitEncode (b :: z')).map M.inputAlphabet.symm)) =
          some (liftGuardCfg M (initList M.tm ((bitEncode z').map M.inputAlphabet.symm))) := by
        change some (TM2.stepAux ((guardTM M).m none) (none, M.tm.initialState)
          (initList (guardTM M) ((bitEncode (b :: z')).map M.inputAlphabet.symm)).stk) = _
        have hk0 : (initList (guardTM M) ((bitEncode (b :: z')).map M.inputAlphabet.symm)).stk M.tm.k₀ =
            M.inputAlphabet.symm true :: M.inputAlphabet.symm b :: M.inputAlphabet.symm false ::
              (bitEncode z').map M.inputAlphabet.symm := by
          simp [initList, guardTM, bitEncode_listBool_cons]
        simp only [guardTM, TM2.stepAux, hk0, List.head?_cons, Option.map_some,
          Option.isSome_some, cond_true, List.tail_cons, Function.update_self, Function.update_idem]
        apply congrArg some
        simp only [liftGuardCfg, initList, guardTM, Option.map_some]
        congr 1
        funext k
        by_cases hk : k = M.tm.k₀
        · subst hk; simp
        · simp [hk]
      have hrun := guard_iter M hD.steps
        (initList M.tm ((bitEncode z').map M.inputAlphabet.symm))
        (haltList M.tm ((bitEncode (D z')).map M.outputAlphabet.symm))
        hD.evals_in_steps
      have hhalt_eq : liftGuardCfg M (haltList M.tm ((bitEncode (D z')).map M.outputAlphabet.symm)) =
          haltList (guardTM M) ((bitEncode (runIfNonempty D (b :: z'))).map
            (M.outputAlphabet.trans boolNotEquiv).symm) := by
        simp only [liftGuardCfg, haltList, guardTM, Option.map_none, runIfNonempty]
        congr 1
        funext k
        by_cases hk : k = M.tm.k₁
        · subst hk
          have hbit : ((bitEncode (!D z')).map (M.outputAlphabet.trans boolNotEquiv).symm) =
              (bitEncode (D z')).map M.outputAlphabet.symm := by
            change [(M.outputAlphabet.trans boolNotEquiv).symm (!D z')] = [M.outputAlphabet.symm (D z')]
            simp [boolNotEquiv]
          simp only [↓reduceDIte]
          exact hbit.symm
        · simp [hk]
      refine ⟨⟨hD.steps + 1, ?_⟩, ?_⟩
      · rw [Function.iterate_succ_apply]
        change (flip bind (guardTM M).step)^[hD.steps]
          ((guardTM M).step (initList (guardTM M) ((bitEncode (b :: z')).map M.inputAlphabet.symm))) = _
        rw [hstep1, hrun, hhalt_eq]
        rfl
      · have hmono := poly_eval_mono M.time (bitEncode_listBool_len_le b z')
        have hle := hD.steps_le_m
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        omega

end RunIfNonempty

/- =========================================================================
   Part 3: Polynomial-time length-check & delimiter preprocessor `prepTM p`
   ========================================================================= -/

def prep (p : Polynomial ℕ) (xw : List Bool × List Bool) : List Bool :=
  if xw.2.length ≤ p.eval xw.1.length then
    true :: (delimit xw.1 ++ xw.2)
  else
    []

section PrepMachine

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

-- Stack indices in `Fin 9`
private abbrev pIn     : Fin 9 := 0
private abbrev pOut    : Fin 9 := 1
private abbrev pXRev   : Fin 9 := 2
private abbrev pUnused : Fin 9 := 3
private abbrev pNCnt   : Fin 9 := 4
private abbrev pNTmp   : Fin 9 := 5
private abbrev pAcc    : Fin 9 := 6
private abbrev pAccTmp : Fin 9 := 7
private abbrev pWRev   : Fin 9 := 8

private abbrev PrepΓ : Fin 9 → Type := fun _ => Bool
private abbrev PrepL (m : ℕ) : Type := Fin 11 ⊕ (Fin m × Fin 4)
private abbrev Prepσ : Type := Option Bool

private abbrev lpDecX     {m : ℕ} : PrepL m := Sum.inl 0
private abbrev lpDecW     {m : ℕ} : PrepL m := Sum.inl 1
private abbrev lpCleanN   {m : ℕ} : PrepL m := Sum.inl 2
private abbrev lpCmpW     {m : ℕ} : PrepL m := Sum.inl 3
private abbrev lpRejNTmp  {m : ℕ} : PrepL m := Sum.inl 4
private abbrev lpRejW     {m : ℕ} : PrepL m := Sum.inl 5
private abbrev lpRejX     {m : ℕ} : PrepL m := Sum.inl 6
private abbrev lpDrainAcc {m : ℕ} : PrepL m := Sum.inl 7
private abbrev lpMoveW    {m : ℕ} : PrepL m := Sum.inl 8
private abbrev lpEncW     {m : ℕ} : PrepL m := Sum.inl 9
private abbrev lpEncX     {m : ℕ} : PrepL m := Sum.inl 10

private abbrev lpMulPop  {m : ℕ} (i : Fin m) : PrepL m := Sum.inr (i, 0)
private abbrev lpMulAdd  {m : ℕ} (i : Fin m) : PrepL m := Sum.inr (i, 1)
private abbrev lpMulRes  {m : ℕ} (i : Fin m) : PrepL m := Sum.inr (i, 2)
private abbrev lpMulBack {m : ℕ} (i : Fin m) : PrepL m := Sum.inr (i, 3)

private def pushTruesStmt {m : ℕ} (k : Fin 9) :
    ℕ → TM2.Stmt PrepΓ (PrepL m) Prepσ → TM2.Stmt PrepΓ (PrepL m) Prepσ
  | 0, next => next
  | n + 1, next => .push k (fun _ => true) (pushTruesStmt k n next)

private lemma stepAux_pushTruesStmt {m : ℕ} (k : Fin 9) (n : ℕ)
    (next : TM2.Stmt PrepΓ (PrepL m) Prepσ) (v : Prepσ) (S : Fin 9 → List Bool) :
    TM2.stepAux (pushTruesStmt k n next) v S =
      TM2.stepAux next v (update S k (List.replicate n true ++ S k)) := by
  induction n generalizing S with
  | zero => simp [pushTruesStmt, Function.update_eq_self]
  | succ n ih =>
    simp only [pushTruesStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.replicate_succ']
    simp [List.append_assoc]

private abbrev prepTM (p : Polynomial ℕ) : FinTM2 :=
  let cs := coeffsDesc p p.natDegree
  let m := cs.length
  let hm : 0 < m := by dsimp [m, cs]; rw [coeffsDesc_length]; omega
  { K := Fin 9
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := pIn
    k₁ := pOut
    Γ := PrepΓ
    Λ := PrepL m
    ΛFin := inferInstance
    main := lpDecX
    σ := Prepσ
    σFin := inferInstance
    initialState := none
    Γk₀Fin := inferInstance
    m := fun l =>
      match l with
      | Sum.inl 0 => -- lpDecX: decode delimit (bitEncode x) from pIn
        .pop pIn (fun _ o => o)
          (.branch (fun v => v.getD false)
            (.pop pIn (fun v _ => v)
              (.pop pIn (fun v _ => v)
                (.pop pIn (fun _ o => o)
                  (.pop pIn (fun v _ => v)
                    (.pop pIn (fun v _ => v)
                      (.push pXRev (fun v => v.getD false)
                        (.push pNCnt (fun _ => true)
                          (.goto (fun _ => lpDecX)))))))))
            (.goto (fun _ => lpDecW)))
      | Sum.inl 1 => -- lpDecW: decode bitEncode w from pIn
        .pop pIn (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.pop pIn (fun _ o => o)
              (.pop pIn (fun v _ => v)
                (.push pWRev (fun v => v.getD false)
                  (.goto (fun _ => lpDecW)))))
            (.goto (fun _ => lpMulPop ⟨0, hm⟩)))
      | Sum.inl 2 => -- lpCleanN: empty pNCnt, goto lpCmpW
        .pop pNCnt (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.goto (fun _ => lpCleanN))
            (.goto (fun _ => lpCmpW)))
      | Sum.inl 3 => -- lpCmpW: compare pWRev against pAcc, saving w to pNTmp
        .pop pWRev (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pNTmp (fun v => v.getD false)
              (.pop pAcc (fun _ o => o)
                (.branch (fun v => v.isSome)
                  (.goto (fun _ => lpCmpW))
                  (.goto (fun _ => lpRejNTmp)))))
            (.goto (fun _ => lpDrainAcc)))
      | Sum.inl 4 => -- lpRejNTmp: drain pNTmp
        .pop pNTmp (fun _ o => o)
          (.branch (fun v => v.isSome) (.goto (fun _ => lpRejNTmp)) (.goto (fun _ => lpRejW)))
      | Sum.inl 5 => -- lpRejW: drain pWRev
        .pop pWRev (fun _ o => o)
          (.branch (fun v => v.isSome) (.goto (fun _ => lpRejW)) (.goto (fun _ => lpRejX)))
      | Sum.inl 6 => -- lpRejX: drain pXRev, halt with pOut = []
        .pop pXRev (fun _ o => o)
          (.branch (fun v => v.isSome) (.goto (fun _ => lpRejX)) (.load (fun _ => none) .halt))
      | Sum.inl 7 => -- lpDrainAcc: drain remaining pAcc
        .pop pAcc (fun _ o => o)
          (.branch (fun v => v.isSome) (.goto (fun _ => lpDrainAcc)) (.goto (fun _ => lpMoveW)))
      | Sum.inl 8 => -- lpMoveW: move pNTmp (w) back to pWRev (w.reverse)
        .pop pNTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pWRev (fun v => v.getD false) (.goto (fun _ => lpMoveW)))
            (.goto (fun _ => lpEncW)))
      | Sum.inl 9 => -- lpEncW: pop b from pWRev, push [false, b, true] to pOut; end push [false, false, true]
        .pop pWRev (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pOut (fun _ => false)
              (.push pOut (fun v => v.getD false)
                (.push pOut (fun _ => true) (.goto (fun _ => lpEncW)))))
            (.push pOut (fun _ => false)
              (.push pOut (fun _ => false)
                (.push pOut (fun _ => true) (.goto (fun _ => lpEncX))))))
      | Sum.inl 10 => -- lpEncX: pop b from pXRev, push [false, b, true, false, true, true] to pOut; end push [false, true, true] & halt
        .pop pXRev (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pOut (fun _ => false)
              (.push pOut (fun v => v.getD false)
                (.push pOut (fun _ => true)
                  (.push pOut (fun _ => false)
                    (.push pOut (fun _ => true)
                      (.push pOut (fun _ => true) (.goto (fun _ => lpEncX))))))))
            (.push pOut (fun _ => false)
              (.push pOut (fun _ => true)
                (.push pOut (fun _ => true) (.load (fun _ => none) .halt)))))
      | Sum.inr (idx, 0) => -- lpMulPop
        .pop pAcc (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.goto (fun _ => lpMulAdd idx))
            (.goto (fun _ => lpMulBack idx)))
      | Sum.inr (idx, 1) => -- lpMulAdd
        .pop pNCnt (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pNTmp (fun _ => true)
              (.push pAccTmp (fun _ => true) (.goto (fun _ => lpMulAdd idx))))
            (.goto (fun _ => lpMulRes idx)))
      | Sum.inr (idx, 2) => -- lpMulRes
        .pop pNTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pNCnt (fun _ => true) (.goto (fun _ => lpMulRes idx)))
            (.goto (fun _ => lpMulPop idx)))
      | Sum.inr (idx, 3) => -- lpMulBack
        .pop pAccTmp (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.push pAcc (fun _ => true) (.goto (fun _ => lpMulBack idx)))
            (pushTruesStmt pAcc (cs[idx.val]'idx.isLt)
              (.goto (fun _ =>
                if h : idx.val + 1 < m then lpMulPop ⟨idx.val + 1, h⟩
                else lpCleanN)))) }

private lemma pcfg_eq {p : Polynomial ℕ}
    {l₁ l₂ : Option (prepTM p).Λ} {v₁ v₂ : Prepσ}
    {s₁ s₂ : Fin 9 → List Bool} (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k : Fin 9, s₁ k = s₂ k) :
    (⟨l₁, v₁, s₁⟩ : (prepTM p).Cfg) = ⟨l₂, v₂, s₂⟩ := by
  subst hl; subst hv; congr; funext k; exact hs k

private def evals_step {tm : FinTM2} {c c₁ : tm.Cfg} {out : Option tm.Cfg} {t : ℕ}
    (hstep : tm.step c = some c₁) (hrest : EvalsToInTime tm.step c₁ out t) :
    EvalsToInTime tm.step c out (t + 1) :=
  ⟨⟨hrest.steps + 1, by
      rw [Function.iterate_succ_apply]
      change (flip bind tm.step)^[hrest.steps] (tm.step c) = out
      rw [hstep]
      exact hrest.evals_in_steps⟩,
   Nat.add_le_add_right hrest.steps_le_m 1⟩

private def evals_trans {tm : FinTM2} {a b c : tm.Cfg} {t₁ t₂ : ℕ}
    (h1 : EvalsToInTime tm.step a (some b) t₁)
    (h2 : EvalsToInTime tm.step b (some c) t₂) :
    EvalsToInTime tm.step a (some c) (t₁ + t₂) := by
  have h := EvalsToInTime.trans tm.step t₁ t₂ a b (some c) h1 h2
  rwa [Nat.add_comm] at h

private def evals_mono {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime tm.step a b t₁) (hle : t₁ ≤ t₂) :
    EvalsToInTime tm.step a b t₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evals_cast {tm : FinTM2} {a : tm.Cfg} {b₁ b₂ : Option tm.Cfg} {t₁ t₂ : ℕ}
    (h : EvalsToInTime tm.step a b₁ t₁) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    EvalsToInTime tm.step a b₂ t₂ := by
  subst hb; subst ht; exact h

private def mkPStk (inL outL xRevL unL nCntL nTmpL accL accTmpL wRevL : List Bool) :
    Fin 9 → List Bool
  | ⟨0, _⟩ => inL
  | ⟨1, _⟩ => outL
  | ⟨2, _⟩ => xRevL
  | ⟨3, _⟩ => unL
  | ⟨4, _⟩ => nCntL
  | ⟨5, _⟩ => nTmpL
  | ⟨6, _⟩ => accL
  | ⟨7, _⟩ => accTmpL
  | ⟨8, _⟩ => wRevL

private lemma mkPStk_upd0 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pIn s = mkPStk s b c d e f g h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd1 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pOut s = mkPStk a s c d e f g h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd2 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pXRev s = mkPStk a b s d e f g h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd4 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pNCnt s = mkPStk a b c d s f g h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd5 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pNTmp s = mkPStk a b c d e s g h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd6 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pAcc s = mkPStk a b c d e f s h i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd7 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pAccTmp s = mkPStk a b c d e f g s i := by
  funext k; fin_cases k <;> rfl
private lemma mkPStk_upd8 (a b c d e f g h i s : List Bool) :
    update (mkPStk a b c d e f g h i) pWRev s = mkPStk a b c d e f g h s := by
  funext k; fin_cases k <;> rfl

private lemma bitEncode_listBool_flat (l : List Bool) :
    bitEncode l = l.flatMap (fun b => [true, b, false]) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    change delimit [b] ++ bitEncode tl = true :: b :: false :: tl.flatMap (fun b => [true, b, false])
    rw [ih]; rfl

private lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  simp [bitEncode_listBool_flat, List.flatMap_append]

private lemma bitEncode_pair_eq (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

private lemma bitEncode_pair_len (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  have h1 : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
    intro l; rw [bitEncode_listBool_flat]
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [bitEncode_pair_eq, List.length_append, length_delimit, h1 x, h1 w]; omega

-- Phase 1: Decode x from `delimit (bitEncode x) ++ rest`
private def prepTM_decX (p : Polynomial ℕ) :
    ∀ (x rest xRev : List Bool) (k : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpDecX, v, mkPStk (delimit (bitEncode x) ++ rest) [] xRev [] (List.replicate k true) [] [] [] []⟩
        (some ⟨some lpDecW, some false,
          mkPStk rest [] (x.reverse ++ xRev) [] (List.replicate (k + x.length) true) [] [] [] []⟩)
        (x.length + 1) := by
  intro x
  induction x with
  | nil =>
    intro rest xRev k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpDecX) v
      (mkPStk (false :: rest) [] xRev [] (List.replicate k true) [] [] [] [])) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd0]; rfl
  | cons b tl ih =>
    intro rest xRev k v
    have hstep : (prepTM p).step
        ⟨some lpDecX, v, mkPStk (delimit (bitEncode (b :: tl)) ++ rest) [] xRev [] (List.replicate k true) [] [] [] []⟩ =
        some ⟨some lpDecX, some b,
          mkPStk (delimit (bitEncode tl) ++ rest) [] (b :: xRev) [] (List.replicate (k + 1) true) [] [] [] []⟩ := by
      have hin : delimit (bitEncode (b :: tl)) ++ rest =
          true :: true :: true :: b :: true :: false :: (delimit (bitEncode tl) ++ rest) := by
        simp [bitEncode_listBool_cons, delimit]
      rw [hin]
      change some (TM2.stepAux ((prepTM p).m lpDecX) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd0, mkPStk_upd2, mkPStk_upd4, List.replicate_succ]; rfl
    have hrest := ih rest (b :: xRev) (k + 1) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkPStk, List.reverse_cons, List.append_assoc]; try omega)

-- Phase 2: Decode w from `bitEncode w`
private def prepTM_decW (p : Polynomial ℕ) :
    ∀ (w xRev wRev : List Bool) (n : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpDecW, v, mkPStk (bitEncode w) [] xRev [] (List.replicate n true) [] [] [] wRev⟩
        (some ⟨some (lpMulPop ⟨0, by rw [coeffsDesc_length]; omega⟩), none,
          mkPStk [] [] xRev [] (List.replicate n true) [] [] [] (w.reverse ++ wRev)⟩)
        (w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro xRev wRev n v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpDecW) v _) = _
    simp [prepTM, TM2.stepAux, bitEncode_listBool_nil, mkPStk, mkPStk_upd0]; rfl
  | cons b tl ih =>
    intro xRev wRev n v
    have hstep : (prepTM p).step
        ⟨some lpDecW, v, mkPStk (bitEncode (b :: tl)) [] xRev [] (List.replicate n true) [] [] [] wRev⟩ =
        some ⟨some lpDecW, some b,
          mkPStk (bitEncode tl) [] xRev [] (List.replicate n true) [] [] [] (b :: wRev)⟩ := by
      rw [bitEncode_listBool_cons]
      change some (TM2.stepAux ((prepTM p).m lpDecW) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd0, mkPStk_upd8]; rfl
    have hrest := ih xRev (b :: wRev) n (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk, List.reverse_cons, List.append_assoc]

-- Phase 3: Horner evaluation helpers (mulAdd, mulRes, mulLoop, mulBack, horner)
private def prepTM_mulAdd (p : Polynomial ℕ) (idx : Fin (coeffsDesc p p.natDegree).length)
    (xRev wRev : List Bool) (a : ℕ) :
    ∀ (rem k accT : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some (lpMulAdd idx), v,
          mkPStk [] [] xRev [] (List.replicate rem true) (List.replicate k true)
            (List.replicate a true) (List.replicate accT true) wRev⟩
        (some ⟨some (lpMulRes idx), none,
          mkPStk [] [] xRev [] [] (List.replicate (k + rem) true)
            (List.replicate a true) (List.replicate (accT + rem) true) wRev⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k accT v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m (lpMulAdd idx)) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd4]; rfl
  | succ rem ih =>
    intro k accT v
    have hstep : (prepTM p).step
        ⟨some (lpMulAdd idx), v,
          mkPStk [] [] xRev [] (List.replicate (rem + 1) true) (List.replicate k true)
            (List.replicate a true) (List.replicate accT true) wRev⟩ =
        some ⟨some (lpMulAdd idx), some true,
          mkPStk [] [] xRev [] (List.replicate rem true) (List.replicate (k + 1) true)
            (List.replicate a true) (List.replicate (accT + 1) true) wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m (lpMulAdd idx)) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd4, mkPStk_upd5, mkPStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (accT + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkPStk]; try omega)

private def prepTM_mulRes (p : Polynomial ℕ) (idx : Fin (coeffsDesc p p.natDegree).length)
    (xRev wRev : List Bool) (a accT : ℕ) :
    ∀ (rem k : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some (lpMulRes idx), v,
          mkPStk [] [] xRev [] (List.replicate k true) (List.replicate rem true)
            (List.replicate a true) (List.replicate accT true) wRev⟩
        (some ⟨some (lpMulPop idx), none,
          mkPStk [] [] xRev [] (List.replicate (k + rem) true) []
            (List.replicate a true) (List.replicate accT true) wRev⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m (lpMulRes idx)) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd5]; rfl
  | succ rem ih =>
    intro k v
    have hstep : (prepTM p).step
        ⟨some (lpMulRes idx), v,
          mkPStk [] [] xRev [] (List.replicate k true) (List.replicate (rem + 1) true)
            (List.replicate a true) (List.replicate accT true) wRev⟩ =
        some ⟨some (lpMulRes idx), some true,
          mkPStk [] [] xRev [] (List.replicate (k + 1) true) (List.replicate rem true)
            (List.replicate a true) (List.replicate accT true) wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m (lpMulRes idx)) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd4, mkPStk_upd5, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkPStk]; try omega)

private def prepTM_mulLoop (p : Polynomial ℕ) (idx : Fin (coeffsDesc p p.natDegree).length)
    (xRev wRev : List Bool) (n : ℕ) :
    ∀ (a accT : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some (lpMulPop idx), v,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate a true) (List.replicate accT true) wRev⟩
        (some ⟨some (lpMulBack idx), none,
          mkPStk [] [] xRev [] (List.replicate n true) []
            [] (List.replicate (accT + a * n) true) wRev⟩)
        (a * (2 * n + 3) + 1) := by
  intro a
  induction a with
  | zero =>
    intro accT v
    simp only [Nat.zero_mul, Nat.add_zero]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m (lpMulPop idx)) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd6]; rfl
  | succ a ih =>
    intro accT v
    have hstep : (prepTM p).step
        ⟨some (lpMulPop idx), v,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate (a + 1) true) (List.replicate accT true) wRev⟩ =
        some ⟨some (lpMulAdd idx), some true,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate a true) (List.replicate accT true) wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m (lpMulPop idx)) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd6, List.replicate_succ]; rfl
    have hadd := prepTM_mulAdd p idx xRev wRev a n 0 accT (some true)
    have hres := prepTM_mulRes p idx xRev wRev a (accT + n) n 0 none
    have hrec := ih (accT + n) none
    simp only [Nat.zero_add, List.replicate_zero] at hadd hres
    have hall := evals_trans (evals_step hstep hadd) (evals_trans hres hrec)
    refine evals_cast hall ?_ (by ring)
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkPStk]; try ring)

private def prepTM_mulBack (p : Polynomial ℕ) (idx : Fin (coeffsDesc p p.natDegree).length)
    (xRev wRev : List Bool) (n : ℕ) :
    ∀ (rem k : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some (lpMulBack idx), v,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate k true) (List.replicate rem true) wRev⟩
        (some ⟨some (if h : idx.val + 1 < (coeffsDesc p p.natDegree).length
                     then lpMulPop ⟨idx.val + 1, h⟩ else lpCleanN), none,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate ((coeffsDesc p p.natDegree)[idx.val]'idx.isLt + k + rem) true) [] wRev⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro k v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m (lpMulBack idx)) v _) = _
    simp only [prepTM, TM2.stepAux, mkPStk, List.replicate_zero, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil, stepAux_pushTruesStmt]
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk, pAcc, pAccTmp]
  | succ rem ih =>
    intro k v
    have hstep : (prepTM p).step
        ⟨some (lpMulBack idx), v,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate k true) (List.replicate (rem + 1) true) wRev⟩ =
        some ⟨some (lpMulBack idx), some true,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate (k + 1) true) (List.replicate rem true) wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m (lpMulBack idx)) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd6, mkPStk_upd7, List.replicate_succ]; rfl
    have hrest := ih (k + 1) (some true)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> (simp [mkPStk]; try omega)

private def prepTM_horner (p : Polynomial ℕ) (xRev wRev : List Bool) (n : ℕ) :
    ∀ (rem : ℕ) (k : ℕ) (hk : k + rem = (coeffsDesc p p.natDegree).length)
      (hrem : 0 < rem) (v : Prepσ),
      let acc0 := hornerEval n ((coeffsDesc p p.natDegree).take k) 0
      EvalsToInTime (prepTM p).step
        ⟨some (lpMulPop ⟨k, by omega⟩), v,
          mkPStk [] [] xRev [] (List.replicate n true) [] (List.replicate acc0 true) [] wRev⟩
        (some ⟨some lpCleanN, none,
          mkPStk [] [] xRev [] (List.replicate n true) [] (List.replicate (p.eval n) true) [] wRev⟩)
        (rem * (p.eval (n + 1) * (3 * n + 3) + 2)) := by
  intro rem
  induction rem with
  | zero => intro _ _ hrem; omega
  | succ rem ih =>
    intro k hk _ v
    set cs := coeffsDesc p p.natDegree with hcs_def
    set idx : Fin cs.length := ⟨k, by omega⟩
    let acc0 := hornerEval n (cs.take k) 0
    have hcs_len : cs.length = p.natDegree + 1 := coeffsDesc_length p p.natDegree
    have hacc0_le : acc0 ≤ p.eval (n + 1) :=
      hornerEval_le_eval_succ p n p.natDegree le_rfl k (by omega)
    have hmul := prepTM_mulLoop p idx xRev wRev n acc0 0 v
    have hback := prepTM_mulBack p idx xRev wRev n (acc0 * n) 0 none
    have hstep_comb : EvalsToInTime (prepTM p).step
        ⟨some (lpMulPop idx), v,
          mkPStk [] [] xRev [] (List.replicate n true) [] (List.replicate acc0 true) [] wRev⟩
        (some ⟨some (if h : k + 1 < cs.length then lpMulPop ⟨k + 1, h⟩ else lpCleanN), none,
          mkPStk [] [] xRev [] (List.replicate n true) []
            (List.replicate (acc0 * n + cs[k]'(by omega)) true) [] wRev⟩)
        (p.eval (n + 1) * (3 * n + 3) + 2) := by
      simp only [Nat.zero_add, Nat.add_zero, List.replicate_zero] at hmul hback
      refine evals_mono (evals_cast (evals_trans hmul hback) ?_ rfl) ?_
      · apply congrArg some; apply pcfg_eq rfl rfl
        intro j; fin_cases j <;> (simp [mkPStk, idx, Nat.add_comm]; try rfl)
      · have h1 : acc0 * (2 * n + 3) ≤ p.eval (n + 1) * (2 * n + 3) :=
          Nat.mul_le_mul_right _ hacc0_le
        have h2 : acc0 * n ≤ p.eval (n + 1) * n := Nat.mul_le_mul_right _ hacc0_le
        have h3 : p.eval (n + 1) * (2 * n + 3) + p.eval (n + 1) * n = p.eval (n + 1) * (3 * n + 3) := by ring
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
      have hlast : acc0 * n + cs[k]'(by omega) = p.eval n := by
        rw [← hhorner_step, htake_all, hcs_def, hornerEval_eq_eval]
      simp only [hnotlt, ↓reduceDIte] at hstep_comb
      refine evals_cast hstep_comb ?_ (by ring)
      rw [hlast]
    | succ rem' =>
      have hlt : k + 1 < cs.length := by omega
      simp only [hlt, ↓reduceDIte] at hstep_comb
      have hrec := ih (k + 1) (by omega) (by omega) none
      rw [hhorner_step] at hrec
      have hall := evals_trans hstep_comb hrec
      exact evals_cast hall rfl (by ring)

-- Phase 4: Clean pNCnt
private def prepTM_cleanN (p : Polynomial ℕ) (xRev wRev : List Bool) (a : ℕ) :
    ∀ (rem : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpCleanN, v, mkPStk [] [] xRev [] (List.replicate rem true) [] (List.replicate a true) [] wRev⟩
        (some ⟨some lpCmpW, none, mkPStk [] [] xRev [] [] [] (List.replicate a true) [] wRev⟩)
        (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpCleanN) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd4]; rfl
  | succ rem ih =>
    intro v
    have hstep : (prepTM p).step
        ⟨some lpCleanN, v, mkPStk [] [] xRev [] (List.replicate (rem + 1) true) [] (List.replicate a true) [] wRev⟩ =
        some ⟨some lpCleanN, some true, mkPStk [] [] xRev [] (List.replicate rem true) [] (List.replicate a true) [] wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpCleanN) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd4, List.replicate_succ]; rfl
    exact evals_step hstep (ih (some true))

-- Reject cleanup loops: lpRejNTmp -> lpRejW -> lpRejX -> halt []
private def prepTM_rejNTmp (p : Polynomial ℕ) (xRev wRev : List Bool) :
    ∀ (nt : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpRejNTmp, v, mkPStk [] [] xRev [] [] nt [] [] wRev⟩
        (some ⟨some lpRejW, none, mkPStk [] [] xRev [] [] [] [] [] wRev⟩)
        (nt.length + 1) := by
  intro nt
  induction nt with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpRejNTmp) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd5]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prepTM p).step
        ⟨some lpRejNTmp, v, mkPStk [] [] xRev [] [] (b :: tl) [] [] wRev⟩ =
        some ⟨some lpRejNTmp, some b, mkPStk [] [] xRev [] [] tl [] [] wRev⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpRejNTmp) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd5]; rfl
    exact evals_step hstep (ih (some b))

private def prepTM_rejW (p : Polynomial ℕ) (xRev : List Bool) :
    ∀ (wRev : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpRejW, v, mkPStk [] [] xRev [] [] [] [] [] wRev⟩
        (some ⟨some lpRejX, none, mkPStk [] [] xRev [] [] [] [] [] []⟩)
        (wRev.length + 1) := by
  intro wRev
  induction wRev with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpRejW) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8]; rfl
  | cons b tl ih =>
    intro v
    have hstep : (prepTM p).step
        ⟨some lpRejW, v, mkPStk [] [] xRev [] [] [] [] [] (b :: tl)⟩ =
        some ⟨some lpRejW, some b, mkPStk [] [] xRev [] [] [] [] [] tl⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpRejW) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8]; rfl
    exact evals_step hstep (ih (some b))

private def prepTM_rejX (p : Polynomial ℕ) :
    ∀ (xRev : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpRejX, v, mkPStk [] [] xRev [] [] [] [] [] []⟩
        (some (haltList (prepTM p) []))
        (xRev.length + 1) := by
  intro xRev
  induction xRev with
  | nil =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpRejX) v _) = _
    simp only [prepTM, TM2.stepAux, mkPStk, List.head?_nil, Option.isSome_none, cond_false,
      List.tail_nil, mkPStk_upd2]
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk]
  | cons b tl ih =>
    intro v
    have hstep : (prepTM p).step
        ⟨some lpRejX, v, mkPStk [] [] (b :: tl) [] [] [] [] [] []⟩ =
        some ⟨some lpRejX, some b, mkPStk [] [] tl [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpRejX) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd2]; rfl
    exact evals_step hstep (ih (some b))

-- Accept path helpers: lpDrainAcc -> lpMoveW -> lpEncW -> lpEncX -> halt
private def prepTM_drainAcc (p : Polynomial ℕ) (xRev nt : List Bool) :
    ∀ (a : ℕ) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpDrainAcc, v, mkPStk [] [] xRev [] [] nt (List.replicate a true) [] []⟩
        (some ⟨some lpMoveW, none, mkPStk [] [] xRev [] [] nt [] [] []⟩)
        (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpDrainAcc) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd6]; rfl
  | succ a ih =>
    intro v
    have hstep : (prepTM p).step
        ⟨some lpDrainAcc, v, mkPStk [] [] xRev [] [] nt (List.replicate (a + 1) true) [] []⟩ =
        some ⟨some lpDrainAcc, some true, mkPStk [] [] xRev [] [] nt (List.replicate a true) [] []⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpDrainAcc) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd6, List.replicate_succ]; rfl
    exact evals_step hstep (ih (some true))

private def prepTM_moveW (p : Polynomial ℕ) (xRev : List Bool) :
    ∀ (nt wRev : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpMoveW, v, mkPStk [] [] xRev [] [] nt [] [] wRev⟩
        (some ⟨some lpEncW, none, mkPStk [] [] xRev [] [] [] [] [] (nt.reverse ++ wRev)⟩)
        (nt.length + 1) := by
  intro nt
  induction nt with
  | nil =>
    intro wRev v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpMoveW) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd5]; rfl
  | cons b tl ih =>
    intro wRev v
    have hstep : (prepTM p).step
        ⟨some lpMoveW, v, mkPStk [] [] xRev [] [] (b :: tl) [] [] wRev⟩ =
        some ⟨some lpMoveW, some b, mkPStk [] [] xRev [] [] tl [] [] (b :: wRev)⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpMoveW) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd5, mkPStk_upd8]; rfl
    have hrest := ih (b :: wRev) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk, List.reverse_cons, List.append_assoc]

private def prepTM_encW (p : Polynomial ℕ) (xRev : List Bool) :
    ∀ (wRev accOut : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpEncW, v, mkPStk [] accOut xRev [] [] [] [] [] wRev⟩
        (some ⟨some lpEncX, none,
          mkPStk [] (true :: false :: false :: bitEncode wRev.reverse ++ accOut) xRev [] [] [] [] [] []⟩)
        (wRev.length + 1) := by
  intro wRev
  induction wRev with
  | nil =>
    intro accOut v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpEncW) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8, mkPStk_upd1, bitEncode_listBool_nil]; rfl
  | cons b tl ih =>
    intro accOut v
    have hstep : (prepTM p).step
        ⟨some lpEncW, v, mkPStk [] accOut xRev [] [] [] [] [] (b :: tl)⟩ =
        some ⟨some lpEncW, some b, mkPStk [] (true :: b :: false :: accOut) xRev [] [] [] [] [] tl⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpEncW) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8, mkPStk_upd1]; rfl
    have hrest := ih (true :: b :: false :: accOut) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk, List.reverse_cons, bitEncode_listBool_append,
      bitEncode_listBool_cons, bitEncode_listBool_nil, List.append_assoc]

private lemma delimit_append_singleton (l : List Bool) (b : Bool) :
    delimit (l ++ [b]) = (l.flatMap (fun c => [true, c])) ++ [true, b, false] := by
  induction l with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.cons_append, delimit, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih]

private lemma delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons c tl ih =>
    simp only [delimit, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih]

private def prepTM_encX (p : Polynomial ℕ) :
    ∀ (xRev accOut : List Bool) (v : Prepσ),
      EvalsToInTime (prepTM p).step
        ⟨some lpEncX, v, mkPStk [] accOut xRev [] [] [] [] [] []⟩
        (some (haltList (prepTM p)
          (true :: true :: false :: bitEncode (xRev.reverse.flatMap (fun c => [true, c])) ++ accOut)))
        (xRev.length + 1) := by
  intro xRev
  induction xRev with
  | nil =>
    intro accOut v
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpEncX) v _) = _
    simp only [prepTM, TM2.stepAux, mkPStk, List.head?_nil, Option.isSome_none, cond_false,
      List.tail_nil, mkPStk_upd2, mkPStk_upd1]
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [mkPStk, pOut, bitEncode_listBool_nil]
  | cons b tl ih =>
    intro accOut v
    have hstep : (prepTM p).step
        ⟨some lpEncX, v, mkPStk [] accOut (b :: tl) [] [] [] [] [] []⟩ =
        some ⟨some lpEncX, some b,
          mkPStk [] (true :: true :: false :: true :: b :: false :: accOut) tl [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((prepTM p).m lpEncX) v _) = _
      simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd2, mkPStk_upd1]; rfl
    have hrest := ih (true :: true :: false :: true :: b :: false :: accOut) (some b)
    refine evals_cast (evals_step hstep hrest) ?_ rfl
    apply congrArg some
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> simp [List.reverse_cons, List.flatMap_append,
      bitEncode_listBool_append, bitEncode_listBool_cons, bitEncode_listBool_nil, List.append_assoc]

-- Phase 5: Compare pWRev against pAcc (handles both accept and reject paths!)
private def prepTM_cmpW (p : Polynomial ℕ) (xRev : List Bool) :
    ∀ (wRev nt : List Bool) (a : ℕ) (v : Prepσ),
      if wRev.length ≤ a then
        EvalsToInTime (prepTM p).step
          ⟨some lpCmpW, v, mkPStk [] [] xRev [] [] nt (List.replicate a true) [] wRev⟩
          (some ⟨some lpDrainAcc, none,
            mkPStk [] [] xRev [] [] (wRev.reverse ++ nt) (List.replicate (a - wRev.length) true) [] []⟩)
          (wRev.length + 1)
      else
        EvalsToInTime (prepTM p).step
          ⟨some lpCmpW, v, mkPStk [] [] xRev [] [] nt (List.replicate a true) [] wRev⟩
          (some (haltList (prepTM p) []))
          (2 * wRev.length + nt.length + xRev.length + 5) := by
  intro wRev
  induction wRev with
  | nil =>
    intro nt a v
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil, List.nil_append, Nat.sub_zero]
    refine evals_step ?_ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux ((prepTM p).m lpCmpW) v _) = _
    simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8]; rfl
  | cons b tl ih =>
    intro nt a v
    cases a with
    | zero =>
      simp
      have hstep : (prepTM p).step
          ⟨some lpCmpW, v, mkPStk [] [] xRev [] [] nt [] [] (b :: tl)⟩ =
          some ⟨some lpRejNTmp, none, mkPStk [] [] xRev [] [] (b :: nt) [] [] tl⟩ := by
        change some (TM2.stepAux ((prepTM p).m lpCmpW) v _) = _
        simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8, mkPStk_upd5, mkPStk_upd6]; rfl
      have h1 := prepTM_rejNTmp p xRev tl (b :: nt) none
      have h2 := prepTM_rejW p xRev tl none
      have h3 := prepTM_rejX p xRev none
      have hall := evals_step hstep (evals_trans h1 (evals_trans h2 h3))
      exact evals_mono hall (by simp; omega)
    | succ a =>
      have hstep : (prepTM p).step
          ⟨some lpCmpW, v, mkPStk [] [] xRev [] [] nt (List.replicate (a + 1) true) [] (b :: tl)⟩ =
          some ⟨some lpCmpW, some true,
            mkPStk [] [] xRev [] [] (b :: nt) (List.replicate a true) [] tl⟩ := by
        change some (TM2.stepAux ((prepTM p).m lpCmpW) v _) = _
        simp [prepTM, TM2.stepAux, mkPStk, mkPStk_upd8, mkPStk_upd5, mkPStk_upd6, List.replicate_succ]; rfl
      have hrec := ih (b :: nt) a (some true)
      by_cases hle : tl.length ≤ a
      · have hle' : (b :: tl).length ≤ a + 1 := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        refine evals_cast (evals_step hstep hrec) ?_ rfl
        apply congrArg some
        apply pcfg_eq rfl rfl
        intro j; fin_cases j <;> simp [mkPStk, List.reverse_cons, List.append_assoc]
      · have hle' : ¬((b :: tl).length ≤ a + 1) := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        exact evals_mono (evals_step hstep hrec) (by simp; omega)

theorem isPolyTime_prep (p : Polynomial ℕ) : IsPolyTime (prep p) := by
  let p1 : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let d := p.natDegree + 1
  let timePoly : Polynomial ℕ :=
    Polynomial.C 20 + Polynomial.C 10 * Polynomial.X +
    Polynomial.C d * (p1 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) + Polynomial.C 2) +
    p1
  refine ⟨{
    tm := prepTM p
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun xw => ?_ }⟩
  rcases xw with ⟨x, w⟩
  set L := (bitEncode (x, w)).length with hL_def
  have hL_eq : L = 6 * x.length + 1 + 3 * w.length := bitEncode_pair_len x w
  have hx_le : x.length ≤ L := by omega
  have hw_le : w.length ≤ L := by omega
  have hinit_map : List.map (Equiv.refl Bool).invFun (bitEncode (x, w)) = bitEncode (x, w) :=
    List.map_id _
  have hhalt_map : List.map (Equiv.refl Bool).invFun (bitEncode (prep p (x, w))) =
      bitEncode (prep p (x, w)) := List.map_id _
  change EvalsToInTime (prepTM p).step
    (initList (prepTM p) (List.map (Equiv.refl Bool).invFun (bitEncode (x, w))))
    (some (haltList (prepTM p) (List.map (Equiv.refl Bool).invFun (bitEncode (prep p (x, w))))))
    (timePoly.eval L)
  rw [hinit_map, hhalt_map]
  have hinit_eq : initList (prepTM p) (bitEncode (x, w)) =
      ⟨some lpDecX, none, mkPStk (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] [] [] []⟩ := by
    apply pcfg_eq rfl rfl
    intro j; fin_cases j <;> rfl
  rw [hinit_eq]
  -- Phases 1–4: decode x, decode w, Horner p.eval x.length, clean pNCnt
  have h1 := prepTM_decX p x (bitEncode w) [] 0 none
  have h2 := prepTM_decW p w x.reverse [] x.length (some false)
  have h3 := prepTM_horner p x.reverse w.reverse x.length (coeffsDesc p p.natDegree).length 0
    (by simp) (by rw [coeffsDesc_length]; omega) none
  have h4 := prepTM_cleanN p x.reverse w.reverse (p.eval x.length) x.length none
  have h1234 : EvalsToInTime (prepTM p).step
      ⟨some lpDecX, none, mkPStk (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] [] [] []⟩
      (some ⟨some lpCmpW, none,
        mkPStk [] [] x.reverse [] [] [] (List.replicate (p.eval x.length) true) [] w.reverse⟩)
      ((x.length + 1) + (w.length + 1) +
        (coeffsDesc p p.natDegree).length * (p.eval (x.length + 1) * (3 * x.length + 3) + 2) +
        (x.length + 1)) := by
    simp only [List.append_nil, Nat.zero_add, List.replicate_zero] at h1 h2
    simp only [List.take_zero, hornerEval, List.replicate_zero] at h3
    exact evals_trans (evals_trans (evals_trans h1 h2) h3) h4
  -- Time polynomial upper bounds
  have hp_le : p.eval x.length ≤ p1.eval L := by
    dsimp [p1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono p (by omega)
  have hp1_le : p.eval (x.length + 1) ≤ p1.eval L := by
    dsimp [p1]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_eval_mono p (by omega)
  have hhorner_le : (coeffsDesc p p.natDegree).length * (p.eval (x.length + 1) * (3 * x.length + 3) + 2) ≤
      d * (p1.eval L * (3 * L + 3) + 2) := by
    rw [coeffsDesc_length]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul hp1_le (by omega : 3 * x.length + 3 ≤ 3 * L + 3)
    omega
  have htime_eval : timePoly.eval L =
      20 + 10 * L + d * (p1.eval L * (3 * L + 3) + 2) + p1.eval L := by
    simp [timePoly]
  -- Phase 5: compare w.length ≤ p.eval x.length
  have hcmp := prepTM_cmpW p x.reverse w.reverse [] (p.eval x.length) none
  by_cases hle : w.length ≤ p.eval x.length
  · have hle' : w.reverse.length ≤ p.eval x.length := by simpa using hle
    simp only [hle', ↓reduceIte] at hcmp
    have hprep : prep p (x, w) = true :: (delimit x ++ w) := by simp [prep, hle]
    rw [hprep]
    have h5 := prepTM_drainAcc p x.reverse (w.reverse.reverse ++ []) (p.eval x.length - w.reverse.length) none
    have h6 := prepTM_moveW p x.reverse (w.reverse.reverse ++ []) [] none
    have h7 := prepTM_encW p x.reverse ((w.reverse.reverse ++ []).reverse ++ []) [] none
    have h8 := prepTM_encX p x.reverse
      (true :: false :: false :: bitEncode ((w.reverse.reverse ++ []).reverse ++ []).reverse ++ []) none
    have hacc_all := evals_trans h1234 (evals_trans hcmp (evals_trans h5 (evals_trans h6 (evals_trans h7 h8))))
    have hhalt_eq : haltList (prepTM p)
        (true :: true :: false :: bitEncode (x.reverse.reverse.flatMap (fun c => [true, c])) ++
          (true :: false :: false :: bitEncode ((w.reverse.reverse ++ []).reverse ++ []).reverse ++ [])) =
        haltList (prepTM p) (bitEncode (true :: (delimit x ++ w))) := by
      congr 1
      simp only [List.reverse_reverse, List.append_nil, bitEncode_listBool_cons,
        bitEncode_listBool_append, delimit_eq_flatMap, bitEncode_listBool_nil, List.append_assoc]
      rfl
    refine evals_mono (evals_cast hacc_all (by rw [hhalt_eq]) rfl) ?_
    rw [htime_eval]
    simp only [List.length_reverse, List.append_nil]
    omega
  · have hle' : ¬(w.reverse.length ≤ p.eval x.length) := by simpa using hle
    simp only [hle', ↓reduceIte] at hcmp
    have hprep : prep p (x, w) = [] := by simp [prep, hle]
    rw [hprep, bitEncode_listBool_nil]
    have hrej_all := evals_trans h1234 hcmp
    refine evals_mono hrej_all ?_
    rw [htime_eval]
    simp only [List.length_reverse, List.length_nil]
    omega

end PrepMachine

end PneNPR9H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16.H1 := by
  rintro p D ⟨M⟩
  obtain ⟨M₁⟩ := PneNPR9H2.isPolyTime_prep p
  have M₂ := PneNPR9H2.runIfNonemptyTM M
  have hcomp : ComplexityTheory.IsPolyTime (PneNPR9H2.runIfNonempty D ∘ PneNPR9H2.prep p) :=
    ⟨PneNPR9H2.seqComp M₁ M₂⟩
  have hfun : (PneNPR9H2.runIfNonempty D ∘ PneNPR9H2.prep p) =
      (fun xw : List Bool × List Bool =>
        decide (xw.2.length ≤ p.eval xw.1.length) && !D (BitstringEncoding.delimit xw.1 ++ xw.2)) := by
    funext ⟨x, w⟩
    by_cases h : w.length ≤ p.eval x.length <;>
      simp [PneNPR9H2.runIfNonempty, PneNPR9H2.prep, h]
  rwa [hfun] at hcomp
