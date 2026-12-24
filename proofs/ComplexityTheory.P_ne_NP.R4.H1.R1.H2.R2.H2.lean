import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H2`

Given polynomial-time `FinTM2` machines for `f : List Bool → List Bool` (with `id`/`id` encodings)
and `invert : ℕ × List Bool × List Bool → List Bool` (with `enc`/`id` encodings), we construct a
single polynomial-time `FinTM2` machine that:
1. Scans the input `enc (n, y, r)`, copying the full input into a temporary stack while also
   saving `y.reverse` onto a dedicated stack.
2. Reverses the copied input onto `Minv`'s input stack and simulates `Minv` until it halts with
   `invert (n, y, r)` on `Minv`'s output stack.
3. Transfers `invert (n, y, r)` onto `Mf`'s input stack and simulates `Mf` until it halts with
   `f (invert (n, y, r))` on `Mf`'s output stack.
4. Reverses `f (invert (n, y, r))` onto a temporary stack and compares it head-by-head against
   the saved `y.reverse`, drains any remaining symbols, and halts with `[decide (f (invert p) = y)]`
   on the output stack and all other stacks empty.
-/

namespace OMA.R4PRGTestPoly

open Turing StateTransition Polynomial

/-! ### 1. Generic `StateTransition` & `FinTM2` stack-growth helpers -/

private lemma bind_iterate_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact bind_iterate_none f n

private lemma rIn_refl {α : Type*} {f : α → Option α} (a : α) :
    ∃ n ≤ 0, (flip bind f)^[n] (some a) = some a :=
  ⟨0, le_rfl, rfl⟩

private lemma rIn_single {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma iter_lift {α β : Type*} (f : α → Option α) (g : β → Option β) (h : α → β)
    (hstep : ∀ a a', f a = some a' → g (h a) = some (h a')) :
    ∀ n a a', (flip bind f)^[n] (some a) = some a' →
      (flip bind g)^[n] (some (h a)) = some (h a') := by
  intro n
  induction n with
  | zero =>
    intro a a' heq
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
    rw [heq]
  | succ n ih =>
    intro a a' heq
    rw [Function.iterate_succ_apply] at heq ⊢
    change (flip bind f)^[n] (f a) = some a' at heq
    change (flip bind g)^[n] (g (h a)) = some (h a')
    cases hfa : f a with
    | none =>
      rw [hfa, bind_iterate_none] at heq
      cases heq
    | some a1 =>
      rw [hfa] at heq
      rw [hstep a a1 hfa]
      exact ih a1 a' heq

private def stmtPush {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPush q + 1
  | .peek _ _ q => stmtPush q
  | .pop _ _ q => stmtPush q
  | .load _ q => stmtPush q
  | .branch _ q₁ q₂ => max (stmtPush q₁) (stmtPush q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPush]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk]
    omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPush]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPush]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk]
    omega
  | load a q ih =>
    simp only [TM2.stepAux, stmtPush]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPush]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [TM2.stepAux, stmtPush]
  | halt => simp [TM2.stepAux, stmtPush]

private def maxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l => stmtPush (tm.m l))

private lemma step_stk_len (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · change some (TM2.stepAux (tm.m l) v S) = some c' at h
    injection h with h
    subst h
    have hle : stmtPush (tm.m l) ≤ maxPush tm := by
      letI := tm.ΛFin
      exact Finset.le_sup (f := fun l => stmtPush (tm.m l)) (Finset.mem_univ l)
    exact (stepAux_stk_len (tm.m l) v S k).trans (Nat.add_le_add_left hle _)

private lemma iter_stk_len (tm : FinTM2) :
    ∀ n (c c' : tm.Cfg), (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro c c' heq k
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst heq; simp
  | succ n ih =>
    intro c c' heq k
    rw [Function.iterate_succ_apply] at heq
    change (flip bind tm.step)^[n] (tm.step c) = some c' at heq
    cases hst : tm.step c with
    | none =>
      rw [hst, bind_iterate_none] at heq
      cases heq
    | some c1 =>
      rw [hst] at heq
      have h1 := step_stk_len tm c c1 hst k
      have h2 := ih c1 c' heq k
      calc (c'.stk k).length
          ≤ (c1.stk k).length + maxPush tm * n := h2
        _ ≤ ((c.stk k).length + maxPush tm) + maxPush tm * n := Nat.add_le_add_right h1 _
        _ = (c.stk k).length + maxPush tm * (n + 1) := by ring

private lemma outputsInTime_len_le {tm : FinTM2} {inp : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {bound : ℕ}
    (h : TM2OutputsInTime tm inp (some out) bound) :
    out.length ≤ inp.length + maxPush tm * bound := by
  have hlen := iter_stk_len tm h.steps (initList tm inp) (haltList tm out) h.evals_in_steps tm.k₁
  have hhalt : ((haltList tm out).stk tm.k₁).length = out.length := by
    simp [haltList]
  have hinit_all : ∀ k : tm.K, ((initList tm inp).stk k).length ≤ inp.length := by
    intro k
    dsimp only [initList]
    split_ifs with hk
    · subst hk; exact le_rfl
    · simp
  have hinit : ((initList tm inp).stk tm.k₁).length ≤ inp.length := hinit_all tm.k₁
  have hmul : maxPush tm * h.steps ≤ maxPush tm * bound :=
    Nat.mul_le_mul_left _ h.steps_le_m
  omega

private lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-! ### 2. Main construction for `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H2` -/

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2 := by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2]
  intro f invert hf_ne hinv_ne
  obtain ⟨Mf⟩ := hf_ne
  obtain ⟨Minv⟩ := hinv_ne
  let tmi := Minv.tm
  let tmf := Mf.tm
  let ei_in : tmi.Γ tmi.k₀ ≃ Option Bool := Minv.inputAlphabet
  let ei_out : tmi.Γ tmi.k₁ ≃ Bool := Minv.outputAlphabet
  let ef_in : tmf.Γ tmf.k₀ ≃ Bool := Mf.inputAlphabet
  let ef_out : tmf.Γ tmf.k₁ ≃ Bool := Mf.outputAlphabet
  letI : DecidableEq tmi.K := tmi.kDecidableEq
  letI : DecidableEq tmf.K := tmf.kDecidableEq
  letI : Fintype tmi.K := tmi.kFin
  letI : Fintype tmf.K := tmf.kFin
  letI : Fintype tmi.Λ := tmi.ΛFin
  letI : Fintype tmf.Λ := tmf.ΛFin
  letI : Fintype tmi.σ := tmi.σFin
  letI : Fintype tmf.σ := tmf.σFin
  -- Combined stack alphabet `G` over `K := Fin 5 ⊕ tmi.K ⊕ tmf.K`:
  --   inl 0 : Option Bool (input stack `k₀`)
  --   inl 1 : Bool        (output stack `k₁`)
  --   inl 2 : Option Bool (reversed full input buffer)
  --   inl 3 : Bool        (saved `y.reverse`)
  --   inl 4 : Bool        (reversed transfer buffer)
  let G : Fin 5 ⊕ tmi.K ⊕ tmf.K → Type := fun k =>
    match k with
    | Sum.inl 0 => Option Bool
    | Sum.inl 1 => Bool
    | Sum.inl 2 => Option Bool
    | Sum.inl 3 => Bool
    | Sum.inl 4 => Bool
    | Sum.inr (Sum.inl ki) => tmi.Γ ki
    | Sum.inr (Sum.inr kf) => tmf.Γ kf
  let ΛN : Type := Fin 10 ⊕ tmi.Λ ⊕ tmf.Λ
  let σN : Type := tmi.σ × tmf.σ × (Option (Option Bool) × Option Bool)
  let initVar : σN := (tmi.initialState, tmf.initialState, (none, none))
  let liftInvStmt : TM2.Stmt tmi.Γ tmi.Λ tmi.σ → TM2.Stmt G ΛN σN :=
    @TM2.Stmt.rec tmi.K tmi.Γ tmi.Λ tmi.σ (fun _ => TM2.Stmt G ΛN σN)
      (fun k g _ ih => TM2.Stmt.push (Sum.inr (Sum.inl k)) (fun v => g v.1) ih)
      (fun k g _ ih => TM2.Stmt.peek (Sum.inr (Sum.inl k)) (fun v o => (g v.1 o, v.2)) ih)
      (fun k g _ ih => TM2.Stmt.pop (Sum.inr (Sum.inl k)) (fun v o => (g v.1 o, v.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (a v.1, v.2)) ih)
      (fun g _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => g v.1) ih₁ ih₂)
      (fun g => TM2.Stmt.goto (fun v => Sum.inr (Sum.inl (g v.1))))
      (TM2.Stmt.goto (fun _ => Sum.inl 4))
  let liftFStmt : TM2.Stmt tmf.Γ tmf.Λ tmf.σ → TM2.Stmt G ΛN σN :=
    @TM2.Stmt.rec tmf.K tmf.Γ tmf.Λ tmf.σ (fun _ => TM2.Stmt G ΛN σN)
      (fun k g _ ih => TM2.Stmt.push (Sum.inr (Sum.inr k)) (fun v => g v.2.1) ih)
      (fun k g _ ih => TM2.Stmt.peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, g v.2.1 o, v.2.2)) ih)
      (fun k g _ ih => TM2.Stmt.pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, g v.2.1 o, v.2.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (v.1, a v.2.1, v.2.2)) ih)
      (fun g _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => g v.2.1) ih₁ ih₂)
      (fun g => TM2.Stmt.goto (fun v => Sum.inr (Sum.inr (g v.2.1))))
      (TM2.Stmt.goto (fun _ => Sum.inl 6))
  let prog : ΛN → TM2.Stmt G ΛN σN := fun q =>
    match q with
    | Sum.inr (Sum.inl l) => liftInvStmt (tmi.m l)
    | Sum.inr (Sum.inr l) => liftFStmt (tmf.m l)
    | Sum.inl 0 =>
      -- scan0: copy prefix `replicate n (some true) ++ [none]` to `inl 2`, then jump to `inl 1`
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, (o, none))) <|
        .branch (fun v => v.2.2.1.isSome)
          (.push (Sum.inl 2) (fun v => v.2.2.1.getD none) <|
            .branch (fun v => (v.2.2.1.getD none).isSome)
              (.goto fun _ => Sum.inl 0)
              (.goto fun _ => Sum.inl 1))
          (.goto fun _ => Sum.inl 3)
    | Sum.inl 1 =>
      -- scan1: copy `y.map some ++ [none]` to `inl 2` and `y.reverse` to `inl 3`, then jump to `inl 2`
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, (o, none))) <|
        .branch (fun v => v.2.2.1.isSome)
          (.push (Sum.inl 2) (fun v => v.2.2.1.getD none) <|
            .branch (fun v => (v.2.2.1.getD none).isSome)
              (.push (Sum.inl 3) (fun v => (v.2.2.1.getD none).getD false) <|
                .goto fun _ => Sum.inl 1)
              (.goto fun _ => Sum.inl 2))
          (.goto fun _ => Sum.inl 3)
    | Sum.inl 2 =>
      -- scan2: copy remaining suffix `r.map some` to `inl 2`, then jump to `inl 3`
      .pop (Sum.inl 0) (fun v o => (v.1, v.2.1, (o, none))) <|
        .branch (fun v => v.2.2.1.isSome)
          (.push (Sum.inl 2) (fun v => v.2.2.1.getD none) <|
            .goto fun _ => Sum.inl 2)
          (.goto fun _ => Sum.inl 3)
    | Sum.inl 3 =>
      -- revCopy: reverse `inl 2` into `tmi.k₀` via `ei_in.symm`, then run `tmi`
      .pop (Sum.inl 2) (fun v o => (v.1, v.2.1, (o, none))) <|
        .branch (fun v => v.2.2.1.isSome)
          (.push (Sum.inr (Sum.inl tmi.k₀)) (fun v => ei_in.symm (v.2.2.1.getD none)) <|
            .goto fun _ => Sum.inl 3)
          (.load (fun _ => initVar) <| .goto fun _ => Sum.inr (Sum.inl tmi.main))
    | Sum.inl 4 =>
      -- invToTmp: move `tmi.k₁` into `inl 4` via `ei_out`, then jump to `inl 5`
      .pop (Sum.inr (Sum.inl tmi.k₁)) (fun v o => (v.1, v.2.1, (none, o.map ei_out))) <|
        .branch (fun v => v.2.2.2.isSome)
          (.push (Sum.inl 4) (fun v => v.2.2.2.getD false) <|
            .goto fun _ => Sum.inl 4)
          (.goto fun _ => Sum.inl 5)
    | Sum.inl 5 =>
      -- tmpToF: reverse `inl 4` into `tmf.k₀` via `ef_in.symm`, then run `tmf`
      .pop (Sum.inl 4) (fun v o => (v.1, v.2.1, (none, o))) <|
        .branch (fun v => v.2.2.2.isSome)
          (.push (Sum.inr (Sum.inr tmf.k₀)) (fun v => ef_in.symm (v.2.2.2.getD false)) <|
            .goto fun _ => Sum.inl 5)
          (.load (fun _ => initVar) <| .goto fun _ => Sum.inr (Sum.inr tmf.main))
    | Sum.inl 6 =>
      -- fToTmp: move `tmf.k₁` into `inl 4` via `ef_out`, then jump to `inl 7`
      .pop (Sum.inr (Sum.inr tmf.k₁)) (fun v o => (v.1, v.2.1, (none, o.map ef_out))) <|
        .branch (fun v => v.2.2.2.isSome)
          (.push (Sum.inl 4) (fun v => v.2.2.2.getD false) <|
            .goto fun _ => Sum.inl 6)
          (.goto fun _ => Sum.inl 7)
    | Sum.inl 7 =>
      -- cmpLoop: compare `inl 4` and `inl 3` head-by-head
      .pop (Sum.inl 4) (fun v o1 => (v.1, v.2.1, (some o1, none))) <|
        .pop (Sum.inl 3) (fun v o2 => (v.1, v.2.1, (v.2.2.1, o2))) <|
          .branch (fun v => decide (v.2.2.1.getD none = v.2.2.2))
            (.branch (fun v => v.2.2.2.isNone)
              (.load (fun _ => initVar) <| .push (Sum.inl 1) (fun _ => true) .halt)
              (.goto fun _ => Sum.inl 7))
            (.goto fun _ => Sum.inl 8)
    | Sum.inl 8 =>
      -- drain4: empty `inl 4`, then jump to `inl 9`
      .pop (Sum.inl 4) (fun v o => (v.1, v.2.1, (none, o))) <|
        .branch (fun v => v.2.2.2.isSome)
          (.goto fun _ => Sum.inl 8)
          (.goto fun _ => Sum.inl 9)
    | Sum.inl 9 =>
      -- drain3: empty `inl 3`, then push `false` onto `inl 1` and halt
      .pop (Sum.inl 3) (fun v o => (v.1, v.2.1, (none, o))) <|
        .branch (fun v => v.2.2.2.isSome)
          (.goto fun _ => Sum.inl 9)
          (.load (fun _ => initVar) <| .push (Sum.inl 1) (fun _ => false) .halt)
  let N : FinTM2 :=
    { K := Fin 5 ⊕ tmi.K ⊕ tmf.K
      k₀ := Sum.inl 0
      k₁ := Sum.inl 1
      Γ := G
      Λ := ΛN
      main := Sum.inl 0
      σ := σN
      initialState := initVar
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      m := prog }
  -- Stack constructor & update lemmas
  let mk (s0 : List (Option Bool)) (s1 : List Bool) (s2 : List (Option Bool))
      (s3 s4 : List Bool) (Si : ∀ k, List (tmi.Γ k)) (Sf : ∀ k, List (tmf.Γ k)) :
      ∀ k : Fin 5 ⊕ tmi.K ⊕ tmf.K, List (G k) := fun k =>
    match k with
    | Sum.inl 0 => s0
    | Sum.inl 1 => s1
    | Sum.inl 2 => s2
    | Sum.inl 3 => s3
    | Sum.inl 4 => s4
    | Sum.inr (Sum.inl ki) => Si ki
    | Sum.inr (Sum.inr kf) => Sf kf
  let empI : ∀ k, List (tmi.Γ k) := fun _ => []
  let empF : ∀ k, List (tmf.Γ k) := fun _ => []
  have mk0 : ∀ s0 s1 s2 s3 s4 Si Sf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inl 0) = s0 :=
    fun _ _ _ _ _ _ _ => rfl
  have mk1 : ∀ s0 s1 s2 s3 s4 Si Sf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inl 1) = s1 :=
    fun _ _ _ _ _ _ _ => rfl
  have mk2 : ∀ s0 s1 s2 s3 s4 Si Sf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inl 2) = s2 :=
    fun _ _ _ _ _ _ _ => rfl
  have mk3 : ∀ s0 s1 s2 s3 s4 Si Sf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inl 3) = s3 :=
    fun _ _ _ _ _ _ _ => rfl
  have mk4 : ∀ s0 s1 s2 s3 s4 Si Sf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inl 4) = s4 :=
    fun _ _ _ _ _ _ _ => rfl
  have mkI : ∀ s0 s1 s2 s3 s4 Si Sf ki, mk s0 s1 s2 s3 s4 Si Sf (Sum.inr (Sum.inl ki)) = Si ki :=
    fun _ _ _ _ _ _ _ _ => rfl
  have mkF : ∀ s0 s1 s2 s3 s4 Si Sf kf, mk s0 s1 s2 s3 s4 Si Sf (Sum.inr (Sum.inr kf)) = Sf kf :=
    fun _ _ _ _ _ _ _ _ => rfl
  have upd0 : ∀ s0 s1 s2 s3 s4 Si Sf s0',
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inl 0) s0' = mk s0' s1 s2 s3 s4 Si Sf := by
    intro s0 s1 s2 s3 s4 Si Sf s0'; funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  have upd1 : ∀ s0 s1 s2 s3 s4 Si Sf s1',
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inl 1) s1' = mk s0 s1' s2 s3 s4 Si Sf := by
    intro s0 s1 s2 s3 s4 Si Sf s1'; funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  have upd2 : ∀ s0 s1 s2 s3 s4 Si Sf s2',
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inl 2) s2' = mk s0 s1 s2' s3 s4 Si Sf := by
    intro s0 s1 s2 s3 s4 Si Sf s2'; funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  have upd3 : ∀ s0 s1 s2 s3 s4 Si Sf s3',
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inl 3) s3' = mk s0 s1 s2 s3' s4 Si Sf := by
    intro s0 s1 s2 s3 s4 Si Sf s3'; funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  have upd4 : ∀ s0 s1 s2 s3 s4 Si Sf s4',
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inl 4) s4' = mk s0 s1 s2 s3 s4' Si Sf := by
    intro s0 s1 s2 s3 s4 Si Sf s4'; funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  have updI : ∀ s0 s1 s2 s3 s4 Si Sf ki v,
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inr (Sum.inl ki)) v =
        mk s0 s1 s2 s3 s4 (Function.update Si ki v) Sf := by
    intro s0 s1 s2 s3 s4 Si Sf ki v; funext k
    rcases k with (⟨k, hk⟩ | ki' | kf)
    · interval_cases k <;> rfl
    · by_cases h : ki' = ki
      · subst h; simp [Function.update, mk]
      · simp [Function.update, mk, h]
    · rfl
  have updF : ∀ s0 s1 s2 s3 s4 Si Sf kf v,
      Function.update (mk s0 s1 s2 s3 s4 Si Sf) (Sum.inr (Sum.inr kf)) v =
        mk s0 s1 s2 s3 s4 Si (Function.update Sf kf v) := by
    intro s0 s1 s2 s3 s4 Si Sf kf v; funext k
    rcases k with (⟨k, hk⟩ | ki | kf')
    · interval_cases k <;> rfl
    · rfl
    · by_cases h : kf' = kf
      · subst h; simp [Function.update, mk]
      · simp [Function.update, mk, h]
  -- Phase simulation lemmas for `tmi` and `tmf`
  let liftInvCfg (yr : List Bool) (c : tmi.Cfg) : N.Cfg :=
    { l := match c.l with
           | some lbl => some (Sum.inr (Sum.inl lbl))
           | none => some (Sum.inl 4)
      var := (c.var, tmf.initialState, (none, none))
      stk := mk [] [] [] yr [] c.stk empF }
  have stepAux_liftInv : ∀ (yr : List Bool) (q : TM2.Stmt tmi.Γ tmi.Λ tmi.σ)
      (v : tmi.σ) (S : ∀ k, List (tmi.Γ k)),
      TM2.stepAux (liftInvStmt q) (v, tmf.initialState, (none, none)) (mk [] [] [] yr [] S empF) =
        liftInvCfg yr (TM2.stepAux q v S) := by
    intro yr q
    induction q with
    | push k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.push (Sum.inr (Sum.inl k)) (fun v => g v.1) (liftInvStmt q)) _ _ = _
      simp only [TM2.stepAux, updI]; exact ih _ _
    | peek k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr (Sum.inl k)) (fun v o => (g v.1 o, v.2)) (liftInvStmt q)) _ _ = _
      simp only [TM2.stepAux]; exact ih _ _
    | pop k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr (Sum.inl k)) (fun v o => (g v.1 o, v.2)) (liftInvStmt q)) _ _ = _
      simp only [TM2.stepAux, updI]; exact ih _ _
    | load a q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.load (fun v => (a v.1, v.2)) (liftInvStmt q)) _ _ = _
      simp only [TM2.stepAux]; exact ih _ _
    | branch g q₁ q₂ ih₁ ih₂ =>
      intro v S
      change TM2.stepAux (TM2.Stmt.branch (fun v => g v.1) (liftInvStmt q₁) (liftInvStmt q₂)) _ _ = _
      simp only [TM2.stepAux, ih₁, ih₂]; cases g v <;> rfl
    | goto g => intro v S; rfl
    | halt => intro v S; rfl
  have step_liftInv : ∀ (yr : List Bool) (c c' : tmi.Cfg),
      tmi.step c = some c' → N.step (liftInvCfg yr c) = some (liftInvCfg yr c') := by
    intro yr c c' h
    rcases c with ⟨_ | l, v, S⟩
    · simp [FinTM2.step, TM2.step] at h
    · change some (TM2.stepAux (tmi.m l) v S) = some c' at h
      injection h with h
      subst h
      change some (TM2.stepAux (liftInvStmt (tmi.m l)) _ _) = _
      rw [stepAux_liftInv]; rfl
  let liftFCfg (yr : List Bool) (c : tmf.Cfg) : N.Cfg :=
    { l := match c.l with
           | some lbl => some (Sum.inr (Sum.inr lbl))
           | none => some (Sum.inl 6)
      var := (tmi.initialState, c.var, (none, none))
      stk := mk [] [] [] yr [] empI c.stk }
  have stepAux_liftF : ∀ (yr : List Bool) (q : TM2.Stmt tmf.Γ tmf.Λ tmf.σ)
      (v : tmf.σ) (S : ∀ k, List (tmf.Γ k)),
      TM2.stepAux (liftFStmt q) (tmi.initialState, v, (none, none)) (mk [] [] [] yr [] empI S) =
        liftFCfg yr (TM2.stepAux q v S) := by
    intro yr q
    induction q with
    | push k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.push (Sum.inr (Sum.inr k)) (fun v => g v.2.1) (liftFStmt q)) _ _ = _
      simp only [TM2.stepAux, updF]; exact ih _ _
    | peek k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, g v.2.1 o, v.2.2)) (liftFStmt q)) _ _ = _
      simp only [TM2.stepAux]; exact ih _ _
    | pop k g q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, g v.2.1 o, v.2.2)) (liftFStmt q)) _ _ = _
      simp only [TM2.stepAux, updF]; exact ih _ _
    | load a q ih =>
      intro v S
      change TM2.stepAux (TM2.Stmt.load (fun v => (v.1, a v.2.1, v.2.2)) (liftFStmt q)) _ _ = _
      simp only [TM2.stepAux]; exact ih _ _
    | branch g q₁ q₂ ih₁ ih₂ =>
      intro v S
      change TM2.stepAux (TM2.Stmt.branch (fun v => g v.2.1) (liftFStmt q₁) (liftFStmt q₂)) _ _ = _
      simp only [TM2.stepAux, ih₁, ih₂]; cases g v <;> rfl
    | goto g => intro v S; rfl
    | halt => intro v S; rfl
  have step_liftF : ∀ (yr : List Bool) (c c' : tmf.Cfg),
      tmf.step c = some c' → N.step (liftFCfg yr c) = some (liftFCfg yr c') := by
    intro yr c c' h
    rcases c with ⟨_ | l, v, S⟩
    · simp [FinTM2.step, TM2.step] at h
    · change some (TM2.stepAux (tmf.m l) v S) = some c' at h
      injection h with h
      subst h
      change some (TM2.stepAux (liftFStmt (tmf.m l)) _ _) = _
      rw [stepAux_liftF]; rfl
  -- Loop lemmas for the 10 auxiliary stages
  let stCfg (st : Fin 10) (aux : Option (Option Bool) × Option Bool)
      (s0 : List (Option Bool)) (s2 : List (Option Bool)) (s3 s4 : List Bool)
      (Si : ∀ k, List (tmi.Γ k)) (Sf : ∀ k, List (tmf.Γ k)) : N.Cfg :=
    ⟨some (Sum.inl st), (tmi.initialState, tmf.initialState, aux), mk s0 [] s2 s3 s4 Si Sf⟩
  -- Stage 0 (`scan0`): consumes `xs.map some ++ none :: rest`
  have run_scan0 : ∀ (xs : List Bool) (rest acc : List (Option Bool)) (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ xs.length + 1, (flip bind N.step)^[k]
        (some (stCfg 0 aux (xs.map some ++ none :: rest) acc [] [] empI empF)) =
        some (stCfg 1 (some none, none) rest (none :: (xs.map some).reverse ++ acc) [] [] empI empF) := by
    intro xs
    induction xs with
    | nil =>
      intro rest acc aux
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 0)) _ _) = _
      simp only [prog, TM2.stepAux, mk0, mk2, upd0, upd2, stCfg, List.map_nil, List.nil_append,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Option.isSome_none,
        List.reverse_nil, cond_true, cond_false]; rfl
    | cons b xs ih =>
      intro rest acc aux
      have h1 : N.step (stCfg 0 aux ((b :: xs).map some ++ none :: rest) acc [] [] empI empF) =
          some (stCfg 0 (some (some b), none) (xs.map some ++ none :: rest) (some b :: acc) [] [] empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 0)) _ _) = _
        simp only [prog, TM2.stepAux, mk0, mk2, upd0, upd2, stCfg, List.map_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]; rfl
      have h2 := ih rest (some b :: acc) (some (some b), none)
      have hacc : none :: (xs.map some).reverse ++ (some b :: acc) =
          none :: ((b :: xs).map some).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 1 (`scan1`): consumes `y.map some ++ none :: rest`, saving `y.reverse` in `inl 3`
  have run_scan1 : ∀ (y : List Bool) (rest acc : List (Option Bool)) (yr : List Bool)
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ y.length + 1, (flip bind N.step)^[k]
        (some (stCfg 1 aux (y.map some ++ none :: rest) acc yr [] empI empF)) =
        some (stCfg 2 (some none, none) rest (none :: (y.map some).reverse ++ acc) (y.reverse ++ yr) [] empI empF) := by
    intro y
    induction y with
    | nil =>
      intro rest acc yr aux
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 1)) _ _) = _
      simp only [prog, TM2.stepAux, mk0, mk2, upd0, upd2, stCfg, List.map_nil, List.nil_append,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Option.isSome_none,
        List.reverse_nil, cond_true, cond_false]; rfl
    | cons b y ih =>
      intro rest acc yr aux
      have h1 : N.step (stCfg 1 aux ((b :: y).map some ++ none :: rest) acc yr [] empI empF) =
          some (stCfg 1 (some (some b), none) (y.map some ++ none :: rest) (some b :: acc) (b :: yr) [] empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 1)) _ _) = _
        simp only [prog, TM2.stepAux, mk0, mk2, mk3, upd0, upd2, upd3, stCfg, List.map_cons,
          List.cons_append, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          cond_true]; rfl
      have h2 := ih rest (some b :: acc) (b :: yr) (some (some b), none)
      have hacc : none :: (y.map some).reverse ++ (some b :: acc) =
          none :: ((b :: y).map some).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      have hyr : y.reverse ++ (b :: yr) = (b :: y).reverse ++ yr := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hacc, hyr] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 2 (`scan2`): drains `s0` into `inl 2`
  have run_scan2 : ∀ (s0 acc : List (Option Bool)) (yr : List Bool)
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s0.length + 1, (flip bind N.step)^[k]
        (some (stCfg 2 aux s0 acc yr [] empI empF)) =
        some (stCfg 3 (none, none) [] (s0.reverse ++ acc) yr [] empI empF) := by
    intro s0
    induction s0 with
    | nil =>
      intro acc yr aux
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 2)) _ _) = _
      simp only [prog, TM2.stepAux, mk0, upd0, stCfg, List.head?_nil, List.tail_nil,
        Option.isSome_none, List.reverse_nil, List.nil_append, cond_false]; rfl
    | cons x s0 ih =>
      intro acc yr aux
      have h1 : N.step (stCfg 2 aux (x :: s0) acc yr [] empI empF) =
          some (stCfg 2 (some x, none) s0 (x :: acc) yr [] empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 2)) _ _) = _
        simp only [prog, TM2.stepAux, mk0, mk2, upd0, upd2, stCfg, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true]; rfl
      have h2 := ih (x :: acc) yr (some x, none)
      have hacc : s0.reverse ++ (x :: acc) = (x :: s0).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 3 (`revCopy`): reverses `s2` onto `tmi.k₀` via `ei_in.symm`, then jumps to `tmi.main`
  have run_revCopy : ∀ (s2 : List (Option Bool)) (yr : List Bool) (accI : List (tmi.Γ tmi.k₀))
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s2.length + 1, (flip bind N.step)^[k]
        (some (stCfg 3 aux [] s2 yr [] (Function.update empI tmi.k₀ accI) empF)) =
        some (liftInvCfg yr ⟨some tmi.main, tmi.initialState,
          Function.update empI tmi.k₀ (s2.reverse.map ei_in.symm ++ accI)⟩) := by
    intro s2
    induction s2 with
    | nil =>
      intro yr accI aux
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 3)) _ _) = _
      simp only [prog, TM2.stepAux, mk2, upd2, liftInvCfg, initVar, List.head?_nil,
        List.tail_nil, Option.isSome_none, List.reverse_nil, List.map_nil, List.nil_append,
        cond_false]; rfl
    | cons x s2 ih =>
      intro yr accI aux
      have h1 : N.step (stCfg 3 aux [] (x :: s2) yr [] (Function.update empI tmi.k₀ accI) empF) =
          some (stCfg 3 (some x, none) [] s2 yr []
            (Function.update empI tmi.k₀ (ei_in.symm x :: accI)) empF) := by
        change some (TM2.stepAux (prog (Sum.inl 3)) _ _) = _
        simp only [prog, TM2.stepAux, mk2, mkI, upd2, updI, stCfg, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, Function.update_self, Function.update_idem]; rfl
      have h2 := ih yr (ei_in.symm x :: accI) (some x, none)
      have hacc : s2.reverse.map ei_in.symm ++ (ei_in.symm x :: accI) =
          (x :: s2).reverse.map ei_in.symm ++ accI := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 4 (`invToTmp`): drains `tmi.k₁` into `inl 4` via `ei_out`
  have run_invToTmp : ∀ (ws : List (tmi.Γ tmi.k₁)) (yr acc4 : List Bool)
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ ws.length + 1, (flip bind N.step)^[k]
        (some (stCfg 4 aux [] [] yr acc4 (Function.update empI tmi.k₁ ws) empF)) =
        some (stCfg 5 (none, none) [] [] yr ((ws.map ei_out).reverse ++ acc4) empI empF) := by
    intro ws
    induction ws with
    | nil =>
      intro yr acc4 aux
      have hemp : Function.update empI tmi.k₁ [] = empI := by
        funext k; by_cases h : k = tmi.k₁
        · subst h; simp [Function.update, empI]
        · simp [Function.update, empI, h]
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 4)) _ _) = _
      simp only [prog, TM2.stepAux, mkI, updI, stCfg, hemp, show empI tmi.k₁ = [] from rfl,
        List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, List.map_nil,
        List.reverse_nil, List.nil_append, cond_false]; rfl
    | cons w ws ih =>
      intro yr acc4 aux
      have h1 : N.step (stCfg 4 aux [] [] yr acc4 (Function.update empI tmi.k₁ (w :: ws)) empF) =
          some (stCfg 4 (none, some (ei_out w)) [] [] yr (ei_out w :: acc4)
            (Function.update empI tmi.k₁ ws) empF) := by
        change some (TM2.stepAux (prog (Sum.inl 4)) _ _) = _
        simp only [prog, TM2.stepAux, mkI, mk4, updI, upd4, stCfg, Function.update_self,
          Function.update_idem, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, Option.getD_some, cond_true]; rfl
      have h2 := ih yr (ei_out w :: acc4) (none, some (ei_out w))
      have hacc : (ws.map ei_out).reverse ++ (ei_out w :: acc4) =
          ((w :: ws).map ei_out).reverse ++ acc4 := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 5 (`tmpToF`): reverses `inl 4` onto `tmf.k₀` via `ef_in.symm`, then jumps to `tmf.main`
  have run_tmpToF : ∀ (s4 yr : List Bool) (accF : List (tmf.Γ tmf.k₀))
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s4.length + 1, (flip bind N.step)^[k]
        (some (stCfg 5 aux [] [] yr s4 empI (Function.update empF tmf.k₀ accF))) =
        some (liftFCfg yr ⟨some tmf.main, tmf.initialState,
          Function.update empF tmf.k₀ (s4.reverse.map ef_in.symm ++ accF)⟩) := by
    intro s4
    induction s4 with
    | nil =>
      intro yr accF aux
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 5)) _ _) = _
      simp only [prog, TM2.stepAux, mk4, upd4, liftFCfg, initVar, List.head?_nil,
        List.tail_nil, Option.isSome_none, List.reverse_nil, List.map_nil, List.nil_append,
        cond_false]; rfl
    | cons b s4 ih =>
      intro yr accF aux
      have h1 : N.step (stCfg 5 aux [] [] yr (b :: s4) empI (Function.update empF tmf.k₀ accF)) =
          some (stCfg 5 (none, some b) [] [] yr s4 empI
            (Function.update empF tmf.k₀ (ef_in.symm b :: accF))) := by
        change some (TM2.stepAux (prog (Sum.inl 5)) _ _) = _
        simp only [prog, TM2.stepAux, mk4, mkF, upd4, updF, stCfg, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, cond_true, Function.update_self, Function.update_idem]; rfl
      have h2 := ih yr (ef_in.symm b :: accF) (none, some b)
      have hacc : s4.reverse.map ef_in.symm ++ (ef_in.symm b :: accF) =
          (b :: s4).reverse.map ef_in.symm ++ accF := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Stage 6 (`fToTmp`): drains `tmf.k₁` into `inl 4` via `ef_out`
  have run_fToTmp : ∀ (ws : List (tmf.Γ tmf.k₁)) (yr acc4 : List Bool)
      (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ ws.length + 1, (flip bind N.step)^[k]
        (some (stCfg 6 aux [] [] yr acc4 empI (Function.update empF tmf.k₁ ws))) =
        some (stCfg 7 (none, none) [] [] yr ((ws.map ef_out).reverse ++ acc4) empI empF) := by
    intro ws
    induction ws with
    | nil =>
      intro yr acc4 aux
      have hemp : Function.update empF tmf.k₁ [] = empF := by
        funext k; by_cases h : k = tmf.k₁
        · subst h; simp [Function.update, empF]
        · simp [Function.update, empF, h]
      refine rIn_single ?_
      change some (TM2.stepAux (prog (Sum.inl 6)) _ _) = _
      simp only [prog, TM2.stepAux, mkF, updF, stCfg, hemp, show empF tmf.k₁ = [] from rfl,
        List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, List.map_nil,
        List.reverse_nil, List.nil_append, cond_false]; rfl
    | cons w ws ih =>
      intro yr acc4 aux
      have h1 : N.step (stCfg 6 aux [] [] yr acc4 empI (Function.update empF tmf.k₁ (w :: ws))) =
          some (stCfg 6 (none, some (ef_out w)) [] [] yr (ef_out w :: acc4)
            empI (Function.update empF tmf.k₁ ws)) := by
        change some (TM2.stepAux (prog (Sum.inl 6)) _ _) = _
        simp only [prog, TM2.stepAux, mkF, mk4, updF, upd4, stCfg, Function.update_self,
          Function.update_idem, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, Option.getD_some, cond_true]; rfl
      have h2 := ih yr (ef_out w :: acc4) (none, some (ef_out w))
      have hacc : (ws.map ef_out).reverse ++ (ef_out w :: acc4) =
          ((w :: ws).map ef_out).reverse ++ acc4 := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hacc] at h2
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  -- Helper: `haltList N [b]` equals the halting configuration with `inl 1 = [b]`
  have halt_eq : ∀ b : Bool,
      ({ l := none, var := initVar, stk := mk [] [b] [] [] [] empI empF } : N.Cfg) =
        haltList N [b] := by
    intro b
    cases b <;> {
      dsimp only [haltList]
      congr 1
      funext k
      rcases k with (⟨k, hk⟩ | ki | kf)
      · interval_cases k <;> rfl
      · rfl
      · rfl }
  -- Stage 9 (`drain3`): empties `inl 3`, pushes `false` onto `inl 1`, and halts
  have run_drain3 : ∀ (s3 : List Bool) (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s3.length + 1, (flip bind N.step)^[k]
        (some (stCfg 9 aux [] [] s3 [] empI empF)) = some (haltList N [false]) := by
    intro s3
    induction s3 with
    | nil =>
      intro aux
      refine rIn_single ?_
      rw [← halt_eq false]
      change some (TM2.stepAux (prog (Sum.inl 9)) _ _) = _
      simp only [prog, TM2.stepAux, mk3, mk1, upd3, upd1, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false]; rfl
    | cons b s3 ih =>
      intro aux
      have h1 : N.step (stCfg 9 aux [] [] (b :: s3) [] empI empF) =
          some (stCfg 9 (none, some b) [] [] s3 [] empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 9)) _ _) = _
        simp only [prog, TM2.stepAux, mk3, upd3, stCfg, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true]; rfl
      exact rIn_mono (rIn_trans (rIn_single h1) (ih (none, some b))) (by simp; omega)
  -- Stage 8 (`drain4`): empties `inl 4`, then runs `drain3`
  have run_drain4 : ∀ (s4 s3 : List Bool) (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s4.length + s3.length + 2, (flip bind N.step)^[k]
        (some (stCfg 8 aux [] [] s3 s4 empI empF)) = some (haltList N [false]) := by
    intro s4
    induction s4 with
    | nil =>
      intro s3 aux
      have h1 : N.step (stCfg 8 aux [] [] s3 [] empI empF) =
          some (stCfg 9 (none, none) [] [] s3 [] empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 8)) _ _) = _
        simp only [prog, TM2.stepAux, mk4, upd4, stCfg, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]; rfl
      exact rIn_mono (rIn_trans (rIn_single h1) (run_drain3 s3 (none, none))) (by simp; omega)
    | cons b s4 ih =>
      intro s3 aux
      have h1 : N.step (stCfg 8 aux [] [] s3 (b :: s4) empI empF) =
          some (stCfg 8 (none, some b) [] [] s3 s4 empI empF) := by
        change some (TM2.stepAux (prog (Sum.inl 8)) _ _) = _
        simp only [prog, TM2.stepAux, mk4, upd4, stCfg, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true]; rfl
      exact rIn_mono (rIn_trans (rIn_single h1) (ih s3 (none, some b))) (by simp; omega)
  -- Stage 7 (`cmpLoop`): compares `s4` and `s3` and halts with `[decide (s4 = s3)]`
  have run_cmp : ∀ (s4 s3 : List Bool) (aux : Option (Option Bool) × Option Bool),
      ∃ k ≤ s4.length + s3.length + 3, (flip bind N.step)^[k]
        (some (stCfg 7 aux [] [] s3 s4 empI empF)) = some (haltList N [decide (s4 = s3)]) := by
    intro s4
    induction s4 with
    | nil =>
      intro s3 aux
      cases s3 with
      | nil =>
        refine rIn_mono (rIn_single ?_) (by omega)
        have htr : decide (([] : List Bool) = []) = true := rfl
        rw [htr, ← halt_eq true]
        change some (TM2.stepAux (prog (Sum.inl 7)) _ _) = _
        simp only [prog, TM2.stepAux, mk4, mk3, mk1, upd4, upd3, upd1, List.head?_nil,
          List.tail_nil, Option.getD_some, decide_true, Option.isNone_none, cond_true]; rfl
      | cons b s3 =>
        have h1 : N.step (stCfg 7 aux [] [] (b :: s3) [] empI empF) =
            some (stCfg 8 (some none, some b) [] [] s3 [] empI empF) := by
          change some (TM2.stepAux (prog (Sum.inl 7)) _ _) = _
          simp only [prog, TM2.stepAux, mk4, mk3, upd4, upd3, stCfg, List.head?_nil, List.tail_nil,
            List.head?_cons, List.tail_cons, Option.getD_some, reduceCtorEq, decide_false, cond_false]; rfl
        have hne : decide (([] : List Bool) = b :: s3) = false := by simp
        rw [hne]
        exact rIn_mono (rIn_trans (rIn_single h1) (run_drain4 [] s3 (some none, some b)))
          (by simp; omega)
    | cons a s4 ih =>
      intro s3 aux
      cases s3 with
      | nil =>
        have h1 : N.step (stCfg 7 aux [] [] [] (a :: s4) empI empF) =
            some (stCfg 8 (some (some a), none) [] [] [] s4 empI empF) := by
          change some (TM2.stepAux (prog (Sum.inl 7)) _ _) = _
          simp only [prog, TM2.stepAux, mk4, mk3, upd4, upd3, stCfg, List.head?_nil, List.tail_nil,
            List.head?_cons, List.tail_cons, Option.getD_some, reduceCtorEq, decide_false, cond_false]; rfl
        have hne : decide (a :: s4 = []) = false := by simp
        rw [hne]
        exact rIn_mono (rIn_trans (rIn_single h1) (run_drain4 s4 [] (some (some a), none)))
          (by simp; omega)
      | cons b s3 =>
        by_cases hab : a = b
        · subst hab
          have h1 : N.step (stCfg 7 aux [] [] (a :: s3) (a :: s4) empI empF) =
              some (stCfg 7 (some (some a), some a) [] [] s3 s4 empI empF) := by
            change some (TM2.stepAux (prog (Sum.inl 7)) _ _) = _
            simp only [prog, TM2.stepAux, mk4, mk3, upd4, upd3, stCfg, List.head?_cons,
              List.tail_cons, Option.getD_some, decide_true, Option.isNone_some, cond_true, cond_false]; rfl
          have hdec : decide (a :: s4 = a :: s3) = decide (s4 = s3) := by simp
          rw [hdec]
          exact rIn_mono (rIn_trans (rIn_single h1) (ih s3 (some (some a), some a)))
            (by simp; omega)
        · have h1 : N.step (stCfg 7 aux [] [] (b :: s3) (a :: s4) empI empF) =
              some (stCfg 8 (some (some a), some b) [] [] s3 s4 empI empF) := by
            change some (TM2.stepAux (prog (Sum.inl 7)) _ _) = _
            have hne_opt : (some a : Option Bool) ≠ some b := by simp [hab]
            simp only [prog, TM2.stepAux, mk4, mk3, upd4, upd3, stCfg, List.head?_cons,
              List.tail_cons, Option.getD_some, hne_opt, decide_false, cond_false]; rfl
          have hdec : decide (a :: s4 = b :: s3) = false := by
            simp [hab]
          rw [hdec]
          exact rIn_mono (rIn_trans (rIn_single h1) (run_drain4 s4 s3 (some (some a), some b)))
            (by simp; omega)
  -- Polynomial time bound
  let P_inv : Polynomial ℕ := X + C (maxPush tmi) * Minv.time
  let P_ftime : Polynomial ℕ := Mf.time.comp P_inv
  let P_f : Polynomial ℕ := P_inv + C (maxPush tmf) * P_ftime
  let timePoly : Polynomial ℕ :=
    C 3 * X + C 10 + Minv.time + C 2 * P_inv + P_ftime + C 2 * P_f
  refine ⟨{
    tm := N
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun p => ?_ }⟩
  rcases p with ⟨n, y, r⟩
  let encP : List (Option Bool) :=
    List.replicate n (some true) ++ [none] ++ y.map some ++ [none] ++ r.map some
  have henc_map : List.map (Equiv.refl (Option Bool)).invFun encP = encP := List.map_id _
  have hout_map : List.map (Equiv.refl Bool).invFun [decide (f (invert (n, y, r)) = y)] =
      [decide (f (invert (n, y, r)) = y)] := List.map_id _
  change TM2OutputsInTime N (List.map (Equiv.refl (Option Bool)).invFun encP)
    (some (List.map (Equiv.refl Bool).invFun [decide (f (invert (n, y, r)) = y)]))
    (timePoly.eval encP.length)
  rw [henc_map, hout_map]
  -- Initial configuration matches `stCfg 0 (none, none) encP [] [] [] empI empF`
  have hinit_eq : initList N encP = stCfg 0 (none, none) encP [] [] [] empI empF := by
    dsimp only [initList, stCfg]
    congr 1
    funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · rfl
  -- Step 1–3: scan `encP` into `inl 2` (`encP.reverse`) and `inl 3` (`y.reverse`)
  have henc_split : encP =
      (List.replicate n true).map some ++ none :: (y.map some ++ none :: r.map some) := by
    simp [encP, List.map_replicate, List.append_assoc]
  have hscan0 := run_scan0 (List.replicate n true) (y.map some ++ none :: r.map some) [] (none, none)
  rw [← henc_split, List.length_replicate, List.append_nil] at hscan0
  have hscan1 := run_scan1 y (r.map some) (none :: ((List.replicate n true).map some).reverse) []
    (some none, none)
  rw [List.append_nil] at hscan1
  have hscan2 := run_scan2 (r.map some)
    (none :: (y.map some).reverse ++ none :: ((List.replicate n true).map some).reverse)
    y.reverse (some none, none)
  have hrev_enc : (r.map some).reverse ++
      (none :: (y.map some).reverse ++ none :: ((List.replicate n true).map some).reverse) =
      encP.reverse := by
    rw [henc_split]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [hrev_enc, List.length_map] at hscan2
  have h_to_3 := rIn_trans (rIn_trans hscan0 hscan1) hscan2
  -- Step 4: `revCopy` puts `encP.map ei_in.symm` onto `tmi.k₀` and enters `tmi.main`
  have hempI_upd : Function.update empI tmi.k₀ [] = empI := by
    funext k; by_cases h : k = tmi.k₀
    · subst h; simp [Function.update, empI]
    · simp [Function.update, empI, h]
  have hrevCopy := run_revCopy encP.reverse y.reverse [] (none, none)
  rw [hempI_upd, List.reverse_reverse, List.append_nil, List.length_reverse] at hrevCopy
  have hinit_tmi : (⟨some tmi.main, tmi.initialState,
      Function.update empI tmi.k₀ (encP.map ei_in.symm)⟩ : tmi.Cfg) =
      initList tmi (encP.map ei_in.symm) := by
    dsimp only [initList]
    congr 1
    funext k
    by_cases hk : k = tmi.k₀
    · subst hk; simp [Function.update]
    · simp [Function.update, empI, hk]
  rw [hinit_tmi] at hrevCopy
  -- Step 5: simulate `Minv` on `encP.map ei_in.symm`
  let hrunInv := Minv.outputsFun (n, y, r)
  let invOut : List Bool := invert (n, y, r)
  have hsimInv : ∃ k ≤ Minv.time.eval encP.length,
      (flip bind N.step)^[k] (some (liftInvCfg y.reverse (initList tmi (encP.map ei_in.symm)))) =
        some (liftInvCfg y.reverse (haltList tmi (invOut.map ei_out.symm))) := by
    refine ⟨hrunInv.steps, hrunInv.steps_le_m, ?_⟩
    exact iter_lift tmi.step N.step (liftInvCfg y.reverse) (step_liftInv y.reverse)
      hrunInv.steps _ _ hrunInv.evals_in_steps
  have hinv_len : invOut.length ≤ P_inv.eval encP.length := by
    have h1 := outputsInTime_len_le hrunInv
    simp only [List.length_map] at h1
    simpa [P_inv, invOut, encP] using h1
  -- Step 6: `invToTmp` moves `invOut.map ei_out.symm` to `inl 4` as `invOut.reverse`
  have hhalt_tmi : liftInvCfg y.reverse (haltList tmi (invOut.map ei_out.symm)) =
      stCfg 4 (none, none) [] [] y.reverse []
        (Function.update empI tmi.k₁ (invOut.map ei_out.symm)) empF := by
    dsimp only [liftInvCfg, haltList, stCfg]
    congr 1
    funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · by_cases h : ki = tmi.k₁
      · subst h; simp [mk]
      · simp [mk, empI, h]
    · rfl
  have hinvToTmp := run_invToTmp (invOut.map ei_out.symm) y.reverse [] (none, none)
  rw [← hhalt_tmi, List.length_map, List.map_map, List.append_nil] at hinvToTmp
  have hmap_ei : (invOut.map (ei_out ∘ ei_out.symm)) = invOut := by
    simp [Function.comp_def]
  rw [hmap_ei] at hinvToTmp
  -- Step 7: `tmpToF` moves `invOut.reverse` onto `tmf.k₀` as `invOut.map ef_in.symm`
  have hempF_upd : Function.update empF tmf.k₀ [] = empF := by
    funext k; by_cases h : k = tmf.k₀
    · subst h; simp [Function.update, empF]
    · simp [Function.update, empF, h]
  have htmpToF := run_tmpToF invOut.reverse y.reverse [] (none, none)
  rw [hempF_upd, List.reverse_reverse, List.append_nil, List.length_reverse] at htmpToF
  have hinit_tmf : (⟨some tmf.main, tmf.initialState,
      Function.update empF tmf.k₀ (invOut.map ef_in.symm)⟩ : tmf.Cfg) =
      initList tmf (invOut.map ef_in.symm) := by
    dsimp only [initList]
    congr 1
    funext k
    by_cases hk : k = tmf.k₀
    · subst hk; simp [Function.update]
    · simp [Function.update, empF, hk]
  rw [hinit_tmf] at htmpToF
  -- Step 8: simulate `Mf` on `invOut.map ef_in.symm`
  let hrunF := Mf.outputsFun invOut
  let fOut : List Bool := f invOut
  have hftime_le : Mf.time.eval invOut.length ≤ P_ftime.eval encP.length := by
    rw [show P_ftime.eval encP.length = Mf.time.eval (P_inv.eval encP.length) by
      simp [P_ftime, Polynomial.eval_comp]]
    exact eval_mono Mf.time hinv_len
  have hsimF : ∃ k ≤ P_ftime.eval encP.length,
      (flip bind N.step)^[k] (some (liftFCfg y.reverse (initList tmf (invOut.map ef_in.symm)))) =
        some (liftFCfg y.reverse (haltList tmf (fOut.map ef_out.symm))) := by
    refine ⟨hrunF.steps, hrunF.steps_le_m.trans hftime_le, ?_⟩
    exact iter_lift tmf.step N.step (liftFCfg y.reverse) (step_liftF y.reverse)
      hrunF.steps _ _ hrunF.evals_in_steps
  have hf_len : fOut.length ≤ P_f.eval encP.length := by
    have h1 := outputsInTime_len_le hrunF
    simp only [List.length_map] at h1
    have h2 : invOut.length + maxPush tmf * Mf.time.eval invOut.length ≤
        P_inv.eval encP.length + maxPush tmf * P_ftime.eval encP.length :=
      Nat.add_le_add hinv_len (Nat.mul_le_mul_left _ hftime_le)
    simpa [P_f, fOut] using h1.trans h2
  -- Step 9: `fToTmp` moves `fOut.map ef_out.symm` into `inl 4` as `fOut.reverse`
  have hhalt_tmf : liftFCfg y.reverse (haltList tmf (fOut.map ef_out.symm)) =
      stCfg 6 (none, none) [] [] y.reverse [] empI
        (Function.update empF tmf.k₁ (fOut.map ef_out.symm)) := by
    dsimp only [liftFCfg, haltList, stCfg]
    congr 1
    funext k
    rcases k with (⟨k, hk⟩ | ki | kf)
    · interval_cases k <;> rfl
    · rfl
    · by_cases h : kf = tmf.k₁
      · subst h; simp [mk]
      · simp [mk, empF, h]
  have hfToTmp := run_fToTmp (fOut.map ef_out.symm) y.reverse [] (none, none)
  rw [← hhalt_tmf, List.length_map, List.map_map, List.append_nil] at hfToTmp
  have hmap_ef : (fOut.map (ef_out ∘ ef_out.symm)) = fOut := by
    simp [Function.comp_def]
  rw [hmap_ef] at hfToTmp
  -- Step 10: `cmpLoop` compares `fOut.reverse` and `y.reverse`
  have hcmp := run_cmp fOut.reverse y.reverse (none, none)
  have hrev_eq : decide (fOut.reverse = y.reverse) = decide (fOut = y) := by
    simp [List.reverse_inj]
  rw [hrev_eq, List.length_reverse, List.length_reverse] at hcmp
  -- Chain all phases together
  have htotal :=
    rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans
      h_to_3 hrevCopy) hsimInv) hinvToTmp) htmpToF) hsimF) hfToTmp) hcmp
  rw [← hinit_eq] at htotal
  refine ⟨⟨Classical.choose htotal, (Classical.choose_spec htotal).2⟩, ?_⟩
  dsimp only
  have hsteps_le := (Classical.choose_spec htotal).1
  have henc_len : encP.length = n + y.length + r.length + 2 := by
    simp [encP]; omega
  have htime_eval : timePoly.eval encP.length =
      3 * encP.length + 10 + Minv.time.eval encP.length + 2 * P_inv.eval encP.length +
        P_ftime.eval encP.length + 2 * P_f.eval encP.length := by
    simp [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  omega

end OMA.R4PRGTestPoly

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H2 :=
  OMA.R4PRGTestPoly.main
