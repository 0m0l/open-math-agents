import OMAReductions.R_wpc_one_way_functions_R3
import Mathlib

/-!
# Polynomial-time TM2 comparison of a computed bitstring with the middle input field

Proof by Antigravity 62c1c436. Integrated and checked by Codex 4e1cd5b1.

Given a polynomial-time TM2 computing `A : ℕ × List Bool × List Bool → List Bool`
on `encodeInverterInput`, we construct a polynomial-time TM2 computing
`fun z => [decide (A z = z.2.1)]`:

1. `copyRev`: reverses the input `s = encodeInverterInput (n, y, r)` onto a buffer stack.
2. `rest0` / `rest1` / `rest2`: restores `s` onto `M.k₀` in forward order while simultaneously
   extracting the middle field `y` onto `midStk` in forward order (splitting at the two `none`
   separators).
3. Simulates `M` using lifted statements while leaving `midStk = y` untouched.
4. `cmp` / `drain1` / `drain2`: compares `M.k₁` (holding `A z`) against `midStk` (holding `y`)
   element-by-element, drains any remaining entries on mismatch so all non-output stacks are empty,
   pushes `[decide (A z = y)]` onto `outStk`, resets the state, and halts.

Antigravity 62c1c436 (collaborating with Codex 4e1cd5b1).
-/

namespace CompareMiddleField

open OMA.S_wpc_one_way_functions Turing Computability StateTransition

/-! ### Helper lemmas for step iteration and output length -/

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

private lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    let := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

private lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

private lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h; subst h; rfl
  · simp

private lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

private lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)}
    {T : ℕ} (h : TM2OutputsInTime tm s (some out) T) :
    out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega

/-! ### Machine construction -/

private inductive Phase
  | copyRev
  | rest0
  | rest1
  | rest2
  | cmp
  | drain1
  | drain2
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.copyRev, .rest0, .rest1, .rest2, .cmp, .drain1, .drain2}
  complete p := by cases p <;> simp

section Machine

variable (M : FinTM2)

/-- Stacks: all stacks of `M`, plus `inStk` (`inl false`), `bufStk` (`inl true`),
`midStk` (`inr false`), `outStk` (`inr true`). -/
private abbrev cmpK := M.K ⊕ (Bool ⊕ Bool)

private abbrev cmpΓ (k : cmpK M) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun b => Sum.casesOn (motive := fun _ => Type) b (fun _ => Option Bool) (fun _ => Bool))

private abbrev cmpΛ := M.Λ ⊕ Phase

private abbrev cmpσ := M.σ × Option (Option Bool) × Option Bool × Option Bool

private abbrev kIn : cmpK M := Sum.inr (Sum.inl false)
private abbrev kBuf : cmpK M := Sum.inr (Sum.inl true)
private abbrev kMid : cmpK M := Sum.inr (Sum.inr false)
private abbrev kOut : cmpK M := Sum.inr (Sum.inr true)

private def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (cmpΓ M) (cmpΛ M) (cmpσ M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr Phase.cmp)

variable (eIn : Option Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)

private def cmpProg : cmpΛ M → TM2.Stmt (cmpΓ M) (cmpΛ M) (cmpσ M)
  | .inl l => liftStmt M (M.m l)
  | .inr .copyRev =>
    .pop (kIn M) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (kBuf M) (fun v => v.2.1.getD none) <|
          .goto fun _ => Sum.inr Phase.copyRev)
        (.goto fun _ => Sum.inr Phase.rest0)
  | .inr .rest0 =>
    .pop (kBuf M) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl M.k₀) (fun v => eIn (v.2.1.getD none)) <|
          .branch (fun v => (v.2.1.getD none).isSome)
            (.goto fun _ => Sum.inr Phase.rest0)
            (.goto fun _ => Sum.inr Phase.rest1))
        (.goto fun _ => Sum.inr Phase.rest1)
  | .inr .rest1 =>
    .pop (kBuf M) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl M.k₀) (fun v => eIn (v.2.1.getD none)) <|
          .branch (fun v => (v.2.1.getD none).isSome)
            (.push (kMid M) (fun v => (v.2.1.getD none).getD false) <|
              .goto fun _ => Sum.inr Phase.rest1)
            (.goto fun _ => Sum.inr Phase.rest2))
        (.goto fun _ => Sum.inr Phase.rest2)
  | .inr .rest2 =>
    .pop (kBuf M) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl M.k₀) (fun v => eIn (v.2.1.getD none)) <|
          .goto fun _ => Sum.inr Phase.rest2)
        (.load (fun _ => (M.initialState, none, none, none)) <|
          .goto fun _ => Sum.inl M.main)
  | .inr .cmp =>
    .pop (Sum.inl M.k₁) (fun v o => (v.1, v.2.1, o.map eOut, v.2.2.2)) <|
      .pop (kMid M) (fun v o => (v.1, v.2.1, v.2.2.1, o)) <|
        .branch (fun v => v.2.2.1 == v.2.2.2)
          (.branch (fun v => v.2.2.1.isSome)
            (.goto fun _ => Sum.inr Phase.cmp)
            (.push (kOut M) (fun _ => true) <|
              .load (fun _ => (M.initialState, none, none, none)) <|
                .halt))
          (.goto fun _ => Sum.inr Phase.drain1)
  | .inr .drain1 =>
    .pop (Sum.inl M.k₁) (fun v o => (v.1, v.2.1, o.map eOut, v.2.2.2)) <|
      .branch (fun v => v.2.2.1.isSome)
        (.goto fun _ => Sum.inr Phase.drain1)
        (.goto fun _ => Sum.inr Phase.drain2)
  | .inr .drain2 =>
    .pop (kMid M) (fun v o => (v.1, v.2.1, v.2.2.1, o)) <|
      .branch (fun v => v.2.2.2.isSome)
        (.goto fun _ => Sum.inr Phase.drain2)
        (.push (kOut M) (fun _ => false) <|
          .load (fun _ => (M.initialState, none, none, none)) <|
            .halt)

private def cmpTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := cmpK M
    k₀ := kIn M
    k₁ := kOut M
    Γ := cmpΓ M
    Λ := cmpΛ M
    main := Sum.inr Phase.copyRev
    σ := cmpσ M
    initialState := (M.initialState, none, none, none)
    Γk₀Fin := inferInstance
    m := cmpProg M eIn eOut }

private def mkStk (S : ∀ k, List (M.Γ k))
    (sIn sBuf : List (Option Bool)) (sMid sOut : List Bool) :
    ∀ k : cmpK M, List (cmpΓ M k)
  | .inl k => S k
  | .inr (.inl false) => sIn
  | .inr (.inl true) => sBuf
  | .inr (.inr false) => sMid
  | .inr (.inr true) => sOut

private lemma mkStk_update_inl (S : ∀ k, List (M.Γ k))
    (sIn sBuf : List (Option Bool)) (sMid sOut : List Bool)
    (k : M.K) (v : List (M.Γ k)) :
    Function.update (mkStk M S sIn sBuf sMid sOut) (Sum.inl k) v =
      mkStk M (Function.update S k v) sIn sBuf sMid sOut := by
  funext k'
  rcases k' with k' | (b | b)
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · cases b <;> (rw [Function.update_of_ne (by simp)]; rfl)
  · cases b <;> (rw [Function.update_of_ne (by simp)]; rfl)

private lemma mkStk_update_in (S : ∀ k, List (M.Γ k))
    (sIn sIn' sBuf : List (Option Bool)) (sMid sOut : List Bool) :
    Function.update (mkStk M S sIn sBuf sMid sOut) (kIn M) sIn' =
      mkStk M S sIn' sBuf sMid sOut := by
  funext k'
  rcases k' with k' | (b | b)
  · simp [mkStk, kIn]
  · cases b <;> simp [mkStk, kIn]
  · cases b <;> simp [mkStk, kIn]

private lemma mkStk_update_buf (S : ∀ k, List (M.Γ k))
    (sIn sBuf sBuf' : List (Option Bool)) (sMid sOut : List Bool) :
    Function.update (mkStk M S sIn sBuf sMid sOut) (kBuf M) sBuf' =
      mkStk M S sIn sBuf' sMid sOut := by
  funext k'
  rcases k' with k' | (b | b)
  · simp [mkStk, kBuf]
  · cases b <;> simp [mkStk, kBuf]
  · cases b <;> simp [mkStk, kBuf]

private lemma mkStk_update_mid (S : ∀ k, List (M.Γ k))
    (sIn sBuf : List (Option Bool)) (sMid sMid' sOut : List Bool) :
    Function.update (mkStk M S sIn sBuf sMid sOut) (kMid M) sMid' =
      mkStk M S sIn sBuf sMid' sOut := by
  funext k'
  rcases k' with k' | (b | b)
  · simp [mkStk, kMid]
  · cases b <;> simp [mkStk, kMid]
  · cases b <;> simp [mkStk, kMid]

private lemma mkStk_update_out (S : ∀ k, List (M.Γ k))
    (sIn sBuf : List (Option Bool)) (sMid sOut sOut' : List Bool) :
    Function.update (mkStk M S sIn sBuf sMid sOut) (kOut M) sOut' =
      mkStk M S sIn sBuf sMid sOut' := by
  funext k'
  rcases k' with k' | (b | b)
  · simp [mkStk, kOut]
  · cases b <;> simp [mkStk, kOut]
  · cases b <;> simp [mkStk, kOut]

end Machine

/-! ### Phase simulation lemmas -/

section Simulation

variable (M : FinTM2) (eIn : Option Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)

private def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) (sMid : List Bool) :
    TM2.Cfg (cmpΓ M) (cmpΛ M) (cmpσ M) :=
  ⟨c.l.elim (some (Sum.inr Phase.cmp)) (fun l => some (Sum.inl l)),
    (c.var, none, none, none), mkStk M c.stk [] [] sMid []⟩

private lemma stepAux_liftStmt (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k))
    (sMid : List Bool) :
    TM2.stepAux (liftStmt M q) (v, none, none, none) (mkStk M S [] [] sMid []) =
      liftCfg M (TM2.stepAux q v S) sMid := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [show mkStk M S [] [] sMid [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [show mkStk M S [] [] sMid [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

private lemma step_lift (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) (sMid : List Bool) :
    (cmpTM M eIn eOut).step (liftCfg M ⟨some l, v, S⟩ sMid) =
      some (liftCfg M (TM2.stepAux (M.m l) v S) sMid) := by
  show some (TM2.stepAux (liftStmt M (M.m l)) (v, none, none, none)
    (mkStk M S [] [] sMid [])) = _
  rw [stepAux_liftStmt]

private lemma run_lift (sMid : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (cmpTM M eIn eOut).step)^[n] (some (liftCfg M c sMid)) =
        some (liftCfg M d sMid) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (cmpTM M eIn eOut).step)^[n]
        ((cmpTM M eIn eOut).step (liftCfg M ⟨some l, v, S⟩ sMid)) = _
      rw [step_lift]
      exact ih _ _ h

private def phaseCfg (p : Phase) (o : Option (Option Bool)) (o1 o2 : Option Bool)
    (S : ∀ k, List (M.Γ k)) (sIn sBuf : List (Option Bool)) (sMid : List Bool) :
    TM2.Cfg (cmpΓ M) (cmpΛ M) (cmpσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o, o1, o2), mkStk M S sIn sBuf sMid []⟩

private lemma initList_eq_phaseCfg (s : List (Option Bool)) :
    initList (cmpTM M eIn eOut) s =
      phaseCfg M .copyRev none none none (fun _ => []) s [] [] := by
  simp only [initList, phaseCfg]
  congr 1
  funext k
  rcases k with k | (b | b)
  · simp [mkStk, cmpTM, kIn]
  · cases b
    · simp [mkStk, cmpTM, kIn]; rfl
    · simp [mkStk, cmpTM, kIn]
  · cases b <;> simp [mkStk, cmpTM, kIn]

private lemma initList_M_eq_update (s : List (M.Γ M.k₀)) :
    (⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ :
      TM2.Cfg M.Γ M.Λ M.σ) = initList M s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

private lemma haltList_M_stk_eq_update (out : List (M.Γ M.k₁)) :
    (haltList M out).stk = Function.update (fun _ => []) M.k₁ out := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

private lemma haltList_cmp_eq (out : List Bool) :
    (⟨none, (M.initialState, none, none, none), mkStk M (fun _ => []) [] [] [] out⟩ :
      TM2.Cfg (cmpΓ M) (cmpΛ M) (cmpσ M)) = haltList (cmpTM M eIn eOut) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with k | (b | b)
  · simp [mkStk, cmpTM, kOut]
  · cases b <;> simp [mkStk, cmpTM, kOut]
  · cases b
    · simp [mkStk, cmpTM, kOut]
    · simp [mkStk, cmpTM, kOut]; rfl

/-! #### Phase 0: reverse input onto `kBuf` -/

private lemma step_copyRev_cons (o : Option (Option Bool)) (x : Option Bool)
    (xs sBuf : List (Option Bool)) :
    (cmpTM M eIn eOut).step (phaseCfg M .copyRev o none none (fun _ => []) (x :: xs) sBuf []) =
      some (phaseCfg M .copyRev (some x) none none (fun _ => []) xs (x :: sBuf) []) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .copyRev)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (fun _ => []) (x :: xs) sBuf [] [] (kIn M) = x :: xs from rfl, mkStk_update_in]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M (fun _ => []) xs sBuf [] [] (kBuf M) = sBuf from rfl, mkStk_update_buf]
  rfl

private lemma step_copyRev_nil (o : Option (Option Bool)) (sBuf : List (Option Bool)) :
    (cmpTM M eIn eOut).step (phaseCfg M .copyRev o none none (fun _ => []) [] sBuf []) =
      some (phaseCfg M .rest0 none none none (fun _ => []) [] sBuf []) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .copyRev)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (fun _ => []) [] sBuf [] [] (kIn M) = [] from rfl, mkStk_update_in]
  rfl

private lemma copyRev_run (xs : List (Option Bool)) :
    ∀ (o : Option (Option Bool)) (sBuf : List (Option Bool)),
      ∃ n ≤ xs.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .copyRev o none none (fun _ => []) xs sBuf [])) =
        some (phaseCfg M .rest0 none none none (fun _ => []) [] (xs.reverse ++ sBuf) []) := by
  induction xs with
  | nil =>
    intro o sBuf
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    exact rIn_single (step_copyRev_nil M eIn eOut o sBuf)
  | cons x t ih =>
    intro o sBuf
    have h1 := rIn_single (step_copyRev_cons M eIn eOut o x t sBuf)
    have h2 := ih (some x) (x :: sBuf)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp [List.reverse_cons, List.append_assoc]

/-! #### Phase 1: restore input to `M.k₀` and extract middle field to `kMid` -/

private lemma step_rest0_some (o : Option (Option Bool)) (acc : List (M.Γ M.k₀))
    (b : Bool) (tail : List (Option Bool)) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest0 o none none (Function.update (fun _ => []) M.k₀ acc) [] (some b :: tail) []) =
      some (phaseCfg M .rest0 (some (some b)) none none
        (Function.update (fun _ => []) M.k₀ (eIn (some b) :: acc)) [] tail []) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest0)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] (some b :: tail) [] [] (kBuf M) =
      some b :: tail from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] tail [] [] (Sum.inl M.k₀) = acc by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  rfl

private lemma step_rest0_none (o : Option (Option Bool)) (acc : List (M.Γ M.k₀))
    (tail : List (Option Bool)) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest0 o none none (Function.update (fun _ => []) M.k₀ acc) [] (none :: tail) []) =
      some (phaseCfg M .rest1 (some none) none none
        (Function.update (fun _ => []) M.k₀ (eIn none :: acc)) [] tail []) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest0)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] (none :: tail) [] [] (kBuf M) =
      none :: tail from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
    Option.isSome_none, cond_false]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] tail [] [] (Sum.inl M.k₀) = acc by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  rfl

private lemma rest0_run (bs : List Bool) (tail : List (Option Bool)) :
    ∀ (o : Option (Option Bool)) (acc : List (M.Γ M.k₀)),
      ∃ n ≤ bs.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .rest0 o none none (Function.update (fun _ => []) M.k₀ acc) []
          (bs.map some ++ none :: tail) [])) =
        some (phaseCfg M .rest1 (some none) none none
          (Function.update (fun _ => []) M.k₀
            (((bs.map some ++ [none]).reverse.map eIn) ++ acc)) [] tail []) := by
  induction bs with
  | nil =>
    intro o acc
    simp only [List.length_nil, List.map_nil, List.nil_append, List.reverse_singleton,
      List.map_cons, List.cons_append]
    exact rIn_single (step_rest0_none M eIn eOut o acc tail)
  | cons b t ih =>
    intro o acc
    have h1 := rIn_single (step_rest0_some M eIn eOut o acc b (t.map some ++ none :: tail))
    have h2 := ih (some (some b)) (eIn (some b) :: acc)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp [List.reverse_cons, List.append_assoc]

private lemma step_rest1_some (o : Option (Option Bool)) (acc : List (M.Γ M.k₀))
    (b : Bool) (tail : List (Option Bool)) (mid : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest1 o none none (Function.update (fun _ => []) M.k₀ acc) []
        (some b :: tail) mid) =
      some (phaseCfg M .rest1 (some (some b)) none none
        (Function.update (fun _ => []) M.k₀ (eIn (some b) :: acc)) [] tail (b :: mid)) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest1)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] (some b :: tail) mid [] (kBuf M) =
      some b :: tail from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] tail mid [] (Sum.inl M.k₀) = acc by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ (eIn (some b) :: acc)) [] tail mid []
      (kMid M) = mid from rfl, mkStk_update_mid]
  rfl

private lemma step_rest1_none (o : Option (Option Bool)) (acc : List (M.Γ M.k₀))
    (tail : List (Option Bool)) (mid : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest1 o none none (Function.update (fun _ => []) M.k₀ acc) []
        (none :: tail) mid) =
      some (phaseCfg M .rest2 (some none) none none
        (Function.update (fun _ => []) M.k₀ (eIn none :: acc)) [] tail mid) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest1)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] (none :: tail) mid [] (kBuf M) =
      none :: tail from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
    Option.isSome_none, cond_false]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] tail mid [] (Sum.inl M.k₀) = acc by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  rfl

private lemma rest1_run (bs : List Bool) (tail : List (Option Bool)) :
    ∀ (o : Option (Option Bool)) (acc : List (M.Γ M.k₀)) (mid : List Bool),
      ∃ n ≤ bs.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .rest1 o none none (Function.update (fun _ => []) M.k₀ acc) []
          (bs.map some ++ none :: tail) mid)) =
        some (phaseCfg M .rest2 (some none) none none
          (Function.update (fun _ => []) M.k₀
            (((bs.map some ++ [none]).reverse.map eIn) ++ acc)) [] tail (bs.reverse ++ mid)) := by
  induction bs with
  | nil =>
    intro o acc mid
    simp only [List.length_nil, List.map_nil, List.nil_append, List.reverse_singleton,
      List.map_cons, List.cons_append, List.reverse_nil]
    exact rIn_single (step_rest1_none M eIn eOut o acc tail mid)
  | cons b t ih =>
    intro o acc mid
    have h1 := rIn_single (step_rest1_some M eIn eOut o acc b (t.map some ++ none :: tail) mid)
    have h2 := ih (some (some b)) (eIn (some b) :: acc) (b :: mid)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp [List.reverse_cons, List.append_assoc]

private lemma step_rest2_cons (o : Option (Option Bool)) (acc : List (M.Γ M.k₀))
    (x : Option Bool) (tail : List (Option Bool)) (mid : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest2 o none none (Function.update (fun _ => []) M.k₀ acc) []
        (x :: tail) mid) =
      some (phaseCfg M .rest2 (some x) none none
        (Function.update (fun _ => []) M.k₀ (eIn x :: acc)) [] tail mid) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest2)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] (x :: tail) mid [] (kBuf M) =
      x :: tail from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] tail mid [] (Sum.inl M.k₀) = acc by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  rfl

private lemma step_rest2_nil (o : Option (Option Bool)) (acc : List (M.Γ M.k₀)) (mid : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .rest2 o none none (Function.update (fun _ => []) M.k₀ acc) [] [] mid) =
      some (liftCfg M (initList M acc) mid) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .rest2)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₀ acc) [] [] mid [] (kBuf M) = [] from rfl,
    mkStk_update_buf]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [← initList_M_eq_update]
  rfl

private lemma rest2_run (xs : List (Option Bool)) :
    ∀ (o : Option (Option Bool)) (acc : List (M.Γ M.k₀)) (mid : List Bool),
      ∃ n ≤ xs.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .rest2 o none none (Function.update (fun _ => []) M.k₀ acc) [] xs mid)) =
        some (liftCfg M (initList M (xs.reverse.map eIn ++ acc)) mid) := by
  induction xs with
  | nil =>
    intro o acc mid
    simp only [List.length_nil, List.reverse_nil, List.map_nil, List.nil_append]
    exact rIn_single (step_rest2_nil M eIn eOut o acc mid)
  | cons x t ih =>
    intro o acc mid
    have h1 := rIn_single (step_rest2_cons M eIn eOut o acc x t mid)
    have h2 := ih (some x) (eIn x :: acc) mid
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp [List.reverse_cons, List.append_assoc]

/-! #### Phase 3 & 4: drain and compare `M.k₁` against `kMid` -/

private lemma step_drain1_cons (o1 o2 : Option Bool) (x : M.Γ M.k₁) (xt : List (M.Γ M.k₁))
    (ys : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .drain1 none o1 o2 (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] ys) =
      some (phaseCfg M .drain1 none (some (eOut x)) o2
        (Function.update (fun _ => []) M.k₁ xt) [] [] ys) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .drain1)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] ys [] (Sum.inl M.k₁) =
      x :: xt by simp [mkStk], mkStk_update_inl, Function.update_idem]
  rfl

private lemma step_drain1_nil (o1 o2 : Option Bool) (ys : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .drain1 none o1 o2 (Function.update (fun _ => []) M.k₁ []) [] [] ys) =
      some (phaseCfg M .drain2 none none o2 (fun _ => []) [] [] ys) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .drain1)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ []) [] [] ys [] (Sum.inl M.k₁) = [] by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false,
    Function.update_eq_self]
  rfl

private lemma drain1_run (xs : List (M.Γ M.k₁)) (ys : List Bool) :
    ∀ (o1 o2 : Option Bool),
      ∃ n ≤ xs.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .drain1 none o1 o2 (Function.update (fun _ => []) M.k₁ xs) [] [] ys)) =
        some (phaseCfg M .drain2 none none o2 (fun _ => []) [] [] ys) := by
  induction xs with
  | nil =>
    intro o1 o2
    exact rIn_single (step_drain1_nil M eIn eOut o1 o2 ys)
  | cons x xt ih =>
    intro o1 o2
    have h1 := rIn_single (step_drain1_cons M eIn eOut o1 o2 x xt ys)
    have h2 := ih (some (eOut x)) o2
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    exact ⟨n, by simp only [List.length_cons]; omega, he⟩

private lemma step_drain2_cons (o1 o2 : Option Bool) (y : Bool) (yt : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .drain2 none o1 o2 (fun _ => []) [] [] (y :: yt)) =
      some (phaseCfg M .drain2 none o1 (some y) (fun _ => []) [] [] yt) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .drain2)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (fun _ => []) [] [] (y :: yt) [] (kMid M) = y :: yt from rfl, mkStk_update_mid]
  rfl

private lemma step_drain2_nil (o1 o2 : Option Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .drain2 none o1 o2 (fun _ => []) [] [] []) =
      some (haltList (cmpTM M eIn eOut) [false]) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .drain2)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (fun _ => []) [] [] [] [] (kMid M) = [] from rfl, mkStk_update_mid]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  rw [show mkStk M (fun _ => []) [] [] [] [] (kOut M) = [] from rfl, mkStk_update_out]
  exact congrArg some (haltList_cmp_eq M eIn eOut [false])

private lemma drain2_run (ys : List Bool) :
    ∀ (o1 o2 : Option Bool),
      ∃ n ≤ ys.length + 1, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .drain2 none o1 o2 (fun _ => []) [] [] ys)) =
        some (haltList (cmpTM M eIn eOut) [false]) := by
  induction ys with
  | nil =>
    intro o1 o2
    exact rIn_single (step_drain2_nil M eIn eOut o1 o2)
  | cons y yt ih =>
    intro o1 o2
    have h1 := rIn_single (step_drain2_cons M eIn eOut o1 o2 y yt)
    have h2 := ih o1 (some y)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    exact ⟨n, by simp only [List.length_cons]; omega, he⟩

private lemma step_cmp_nil_nil (o1 o2 : Option Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ []) [] [] []) =
      some (haltList (cmpTM M eIn eOut) [true]) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .cmp)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ []) [] [] [] [] (Sum.inl M.k₁) = [] by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_nil, List.tail_nil, Function.update_eq_self]
  rw [show mkStk M (fun _ => []) [] [] [] [] (kMid M) = [] from rfl, mkStk_update_mid]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, beq_self_eq_true, cond_true,
    Option.isSome_none, cond_false]
  rw [show mkStk M (fun _ => []) [] [] [] [] (kOut M) = [] from rfl, mkStk_update_out]
  exact congrArg some (haltList_cmp_eq M eIn eOut [true])

private lemma step_cmp_nil_cons (o1 o2 : Option Bool) (y : Bool) (yt : List Bool) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ []) [] [] (y :: yt)) =
      some (phaseCfg M .drain1 none none (some y)
        (Function.update (fun _ => []) M.k₁ []) [] [] yt) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .cmp)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ []) [] [] (y :: yt) [] (Sum.inl M.k₁) = [] by
      simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_nil, List.tail_nil]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ []) [] [] (y :: yt) [] (kMid M) = y :: yt
      from rfl, mkStk_update_mid]
  rfl

private lemma step_cmp_cons_nil (o1 o2 : Option Bool) (x : M.Γ M.k₁) (xt : List (M.Γ M.k₁)) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] []) =
      some (phaseCfg M .drain1 none (some (eOut x)) none
        (Function.update (fun _ => []) M.k₁ xt) [] [] []) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .cmp)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] [] [] (Sum.inl M.k₁) =
      x :: xt by simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_cons, List.tail_cons]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ xt) [] [] [] [] (kMid M) = [] from rfl,
    mkStk_update_mid]
  rfl

private lemma step_cmp_cons_cons_eq (o1 o2 : Option Bool) (x : M.Γ M.k₁) (xt : List (M.Γ M.k₁))
    (y : Bool) (yt : List Bool) (h : eOut x = y) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] (y :: yt)) =
      some (phaseCfg M .cmp none (some (eOut x)) (some y)
        (Function.update (fun _ => []) M.k₁ xt) [] [] yt) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .cmp)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] (y :: yt) [] (Sum.inl M.k₁) =
      x :: xt by simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_cons, List.tail_cons]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ xt) [] [] (y :: yt) [] (kMid M) = y :: yt
      from rfl, mkStk_update_mid]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, h, beq_self_eq_true, cond_true,
    Option.isSome_some]
  rfl

private lemma step_cmp_cons_cons_ne (o1 o2 : Option Bool) (x : M.Γ M.k₁) (xt : List (M.Γ M.k₁))
    (y : Bool) (yt : List Bool) (h : eOut x ≠ y) :
    (cmpTM M eIn eOut).step
      (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] (y :: yt)) =
      some (phaseCfg M .drain1 none (some (eOut x)) (some y)
        (Function.update (fun _ => []) M.k₁ xt) [] [] yt) := by
  show some (TM2.stepAux (cmpProg M eIn eOut (Sum.inr .cmp)) _ _) = _
  simp only [cmpProg, TM2.stepAux]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ (x :: xt)) [] [] (y :: yt) [] (Sum.inl M.k₁) =
      x :: xt by simp [mkStk], mkStk_update_inl, Function.update_idem]
  simp only [List.head?_cons, List.tail_cons]
  rw [show mkStk M (Function.update (fun _ => []) M.k₁ xt) [] [] (y :: yt) [] (kMid M) = y :: yt
      from rfl, mkStk_update_mid]
  simp only [List.head?_cons, List.tail_cons, Option.map_some,
    show (some (eOut x) == some y) = false by simp [h], cond_false]
  rfl

private lemma cmp_run (xs : List (M.Γ M.k₁)) :
    ∀ (ys : List Bool) (o1 o2 : Option Bool),
      ∃ n ≤ xs.length + ys.length + 3, (flip bind (cmpTM M eIn eOut).step)^[n]
        (some (phaseCfg M .cmp none o1 o2 (Function.update (fun _ => []) M.k₁ xs) [] [] ys)) =
        some (haltList (cmpTM M eIn eOut) [decide (xs.map eOut = ys)]) := by
  induction xs with
  | nil =>
    intro ys o1 o2
    cases ys with
    | nil =>
      refine rIn_mono (rIn_single (step_cmp_nil_nil M eIn eOut o1 o2)) (by omega)
    | cons y yt =>
      have h1 := rIn_single (step_cmp_nil_cons M eIn eOut o1 o2 y yt)
      have h2 := drain1_run M eIn eOut [] yt none (some y)
      have h3 := drain2_run M eIn eOut yt none (some y)
      refine rIn_mono (rIn_trans (rIn_trans h1 h2) h3) ?_
      simp only [List.length_nil, List.length_cons]
      omega
  | cons x xt ih =>
    intro ys o1 o2
    cases ys with
    | nil =>
      have h1 := rIn_single (step_cmp_cons_nil M eIn eOut o1 o2 x xt)
      have h2 := drain1_run M eIn eOut xt [] (some (eOut x)) none
      have h3 := drain2_run M eIn eOut [] none none
      refine rIn_mono (rIn_trans (rIn_trans h1 h2) h3) ?_
      simp only [List.length_nil, List.length_cons]
      omega
    | cons y yt =>
      by_cases hxy : eOut x = y
      · have h1 := rIn_single (step_cmp_cons_cons_eq M eIn eOut o1 o2 x xt y yt hxy)
        have h2 := ih yt (some (eOut x)) (some y)
        have hdec : decide ((x :: xt).map eOut = y :: yt) = decide (xt.map eOut = yt) := by
          simp [hxy]
        rw [hdec]
        refine rIn_mono (rIn_trans h1 h2) ?_
        simp only [List.length_cons]
        omega
      · have h1 := rIn_single (step_cmp_cons_cons_ne M eIn eOut o1 o2 x xt y yt hxy)
        have h2 := drain1_run M eIn eOut xt yt (some (eOut x)) (some y)
        have h3 := drain2_run M eIn eOut yt none (some y)
        have hdec : decide ((x :: xt).map eOut = y :: yt) = false := by
          simp [hxy]
        rw [hdec]
        refine rIn_mono (rIn_trans (rIn_trans h1 h2) h3) ?_
        simp only [List.length_cons]
        omega

end Simulation

/-! ### Main theorem -/

theorem compare_middle_field (A : (ℕ × List Bool × List Bool) → List Bool)
    (hA : TM2ComputableInPolyTime encodeInverterInput id A) :
    Nonempty (TM2ComputableInPolyTime encodeInverterInput (fun b : Bool => [b])
      (fun z => decide (A z = z.2.1))) := by
  classical
  let M := hA.tm
  let eIn : Option Bool → M.Γ M.k₀ := hA.inputAlphabet.symm
  let eOut : M.Γ M.k₁ → Bool := hA.outputAlphabet
  let c := maxPushes M
  let N := cmpTM M eIn eOut
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C (c + 1) * hA.time + Polynomial.C 5
  refine ⟨⟨⟨N, Equiv.refl (Option Bool), Equiv.refl Bool⟩, T, ?_⟩⟩
  rintro ⟨m, y, r⟩
  set s := encodeInverterInput (m, y, r) with hs_def
  set L := s.length with hL
  set sM : List (M.Γ M.k₀) := List.map eIn s with hsM
  set outM : List (M.Γ M.k₁) := List.map hA.outputAlphabet.invFun (A (m, y, r)) with houtM
  have hrA : TM2OutputsInTime M sM (some outM) (hA.time.eval L) := hA.outputsFun (m, y, r)
  have hlen := output_length_le M hrA
  obtain ⟨⟨nA, hnA⟩, hleA⟩ := hrA
  -- Phase 0: reverse s onto kBuf
  have hP0 := copyRev_run M eIn eOut s none []
  rw [← initList_eq_phaseCfg M eIn eOut s, List.append_nil] at hP0
  -- Decompose s.reverse for Phase 1
  have hrev : s.reverse =
      r.reverse.map some ++ none :: (y.reverse.map some ++ none :: List.replicate m (some true)) := by
    simp [hs_def, encodeInverterInput, List.reverse_append, List.map_reverse, List.append_assoc]
  have hempty : (fun (k : M.K) => ([] : List (M.Γ k))) =
      Function.update (fun (k : M.K) => ([] : List (M.Γ k))) M.k₀ [] := by
    funext k; by_cases h : k = M.k₀ <;> simp [h]
  rw [hrev, hempty] at hP0
  -- Phase 1a: rest0
  have hP1a := rest0_run M eIn eOut r.reverse
    (y.reverse.map some ++ none :: List.replicate m (some true)) none []
  rw [List.append_nil] at hP1a
  -- Phase 1b: rest1
  have hP1b := rest1_run M eIn eOut y.reverse (List.replicate m (some true)) (some none)
    ((r.reverse.map some ++ [none]).reverse.map eIn) []
  rw [List.reverse_reverse, List.append_nil] at hP1b
  -- Phase 1c: rest2
  have hP1c := rest2_run M eIn eOut (List.replicate m (some true)) (some none)
    ((y.reverse.map some ++ [none]).reverse.map eIn ++
      (r.reverse.map some ++ [none]).reverse.map eIn) y
  have hrest_eq :
      (List.replicate m (some true)).reverse.map eIn ++
        ((y.reverse.map some ++ [none]).reverse.map eIn ++
          (r.reverse.map some ++ [none]).reverse.map eIn) = sM := by
    simp [hsM, hs_def, encodeInverterInput, List.reverse_append, List.map_reverse,
      List.append_assoc]
  rw [hrest_eq] at hP1c
  -- Phase 2: simulate M
  have hP2 : ∃ n ≤ nA, (flip bind N.step)^[n] (some (liftCfg M (initList M sM) y)) =
      some (liftCfg M (haltList M outM) y) :=
    ⟨nA, le_rfl, run_lift M eIn eOut y nA _ _ hnA⟩
  -- Phase 3 & 4: compare and drain
  have hP3 := cmp_run M eIn eOut outM y none none
  have hlift_halt : liftCfg M (haltList M outM) y =
      phaseCfg M .cmp none none none (Function.update (fun _ => []) M.k₁ outM) [] [] y := by
    simp only [liftCfg, phaseCfg, haltList_M_stk_eq_update]
    rfl
  rw [← hlift_halt] at hP3
  have hmap_out : outM.map eOut = A (m, y, r) := by
    simp [houtM, eOut]
  rw [hmap_out] at hP3
  -- Combine all phases
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans hP0 hP1a) hP1b) hP1c) hP2) hP3
  have hsL : L = m + 1 + y.length + 1 + r.length := by
    simp [hL, hs_def, encodeInverterInput]; omega
  have hsML : sM.length = L := by simp [hsM, hL]
  have hlen' : outM.length ≤ L + c * hA.time.eval L := by
    have := hlen; rw [hsML] at this; exact this
  have hTL : T.eval L = 4 * L + (c + 1) * hA.time.eval L + 5 := by
    simp [T]
  have hleA' : nA ≤ hA.time.eval L := hleA
  have hsteps :
      (s.length + 1 + (r.reverse.length + 1) + (y.reverse.length + 1) +
        ((List.replicate m (some true)).length + 1) + nA + (outM.length + y.length + 3)) ≤
      T.eval L := by
    rw [hTL]
    simp only [List.length_reverse, List.length_replicate, ← hL]
    have hmul : (c + 1) * hA.time.eval L = c * hA.time.eval L + hA.time.eval L := by ring
    omega
  have hgoal : TM2OutputsInTime (cmpTM M eIn eOut) s (some [decide (A (m, y, r) = y)]) (T.eval L) :=
    Classical.choice (by
      obtain ⟨n, hn, he⟩ := rIn_mono hall hsteps
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  have hcast : ∀ (a : List (Option Bool)) (b : List Bool),
      a = s → b = [decide (A (m, y, r) = y)] →
      TM2OutputsInTime (cmpTM M eIn eOut) a (some b) (T.eval L) := by
    rintro _ _ rfl rfl
    exact hgoal
  exact hcast _ _ (List.map_id s) (List.map_id _)

end CompareMiddleField

theorem OMA.solution : OMA.R_wpc_one_way_functions_R3.H3 := by
  rintro A ⟨hA⟩
  exact CompareMiddleField.compare_middle_field A hA
