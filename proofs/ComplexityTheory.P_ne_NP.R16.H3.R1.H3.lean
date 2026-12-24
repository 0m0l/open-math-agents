import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H3`

Given a tally language `T : DecisionProblem` (`∀ y, T y = true → ∀ b ∈ y, b = true`) and a
multi-stack Turing machine `m : TM2ComputableInTime` deciding the binary compression
`x ↦ T (List.replicate (bin x) true)` in time `m.time n ≤ 2 ^ (C * n + C)`, we construct a
polynomial-time `FinTM2` deciding `T`:

1. Decode `bitEncode y` while checking that every bit of `y` is `true` and counting `N = y.length`
   in unary on stack `1`. If any bit is `false`, drain stacks `0, 1` and halt with `false` (`= T y`).
2. Repeatedly divide the unary counter `N` by `2` to produce `(unbin N).reverse` on stack `3`
   in `≤ 6 * N + 1` steps, where `bin (unbin N) = N` and `2 ^ (unbin N).length ≤ N + 1`.
3. Pop `(unbin N).reverse` to write `bitEncode (unbin N)` onto `m.tm.k₀` (via `m.inputAlphabet.invFun`),
   then run `m.tm` in `m.time (3 * (unbin N).length) ≤ 2 ^ C * (N + 1) ^ (3 * C)` steps.
-/

namespace OMA.PneNPR16H3R1H3

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def bin (x : List Bool) : ℕ :=
  x.foldr (fun b acc => 2 * acc + cond b 2 1) 0

private def unbin : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: unbin (n / 2)

private lemma bin_unbin (n : ℕ) : bin (unbin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => unfold unbin bin; rfl
    | succ n =>
      unfold unbin bin
      simp only [List.foldr_cons]
      have hsub : n / 2 < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n 2)
      have hih : bin (unbin (n / 2)) = n / 2 := ih (n / 2) hsub
      unfold bin at hih
      rw [hih]
      by_cases hmod : n % 2 = 1
      · simp only [hmod, decide_true, cond_true]; omega
      · simp only [hmod, decide_false, cond_false]; omega

private lemma two_pow_len_le_bin_succ (x : List Bool) : 2 ^ x.length ≤ bin x + 1 := by
  induction x with
  | nil => simp [bin]
  | cons b xs ih =>
    simp only [bin, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    cases b
    · change 2 ^ xs.length * 2 ≤ 2 * bin xs + 1 + 1
      have : bin xs = xs.foldr (fun b acc => 2 * acc + cond b 2 1) 0 := rfl
      omega
    · change 2 ^ xs.length * 2 ≤ 2 * bin xs + 2 + 1
      have : bin xs = xs.foldr (fun b acc => 2 * acc + cond b 2 1) 0 := rfl
      omega

private lemma two_pow_unbin_len (n : ℕ) : 2 ^ (unbin n).length ≤ n + 1 := by
  have h := two_pow_len_le_bin_succ (unbin n)
  rw [bin_unbin] at h
  exact h

private lemma unbin_len_le (n : ℕ) : (unbin n).length ≤ n := by
  have h1 := two_pow_unbin_len n
  have h2 : (unbin n).length < 2 ^ (unbin n).length := Nat.lt_two_pow_self
  omega

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (y : List Bool) : (bitEncode y).length = 3 * y.length := by
  induction y with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]
    omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private inductive PreLab
  | checkInit
  | checkY
  | failDrainInp
  | failDrainU
  | divStart
  | divLoop
  | moveHalf
  | emitX
  deriving DecidableEq

private instance : Fintype PreLab where
  elems := {.checkInit, .checkY, .failDrainInp, .failDrainU,
    .divStart, .divLoop, .moveHalf, .emitX}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> simp

section Machine

variable {T : DecisionProblem}
variable (m : TM2ComputableInTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
  (fun x : List Bool => T (List.replicate (bin x) true)))

local instance instMKDec : DecidableEq m.tm.K := m.tm.kDecidableEq
local instance instMKFin : Fintype m.tm.K := m.tm.kFin
local instance instMΛFin : Fintype m.tm.Λ := m.tm.ΛFin
local instance instMσFin : Fintype m.tm.σ := m.tm.σFin
local instance instMΓk₀Fin : Fintype (m.tm.Γ m.tm.k₀) := m.tm.Γk₀Fin

private abbrev CK (m : TM2ComputableInTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
    (fun x : List Bool => T (List.replicate (bin x) true))) := Fin 4 ⊕ m.tm.K

private abbrev CΓ (m : TM2ComputableInTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
    (fun x : List Bool => T (List.replicate (bin x) true))) : CK m → Type
  | .inl _ => Bool
  | .inr k => m.tm.Γ k

private abbrev CΛ (m : TM2ComputableInTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
    (fun x : List Bool => T (List.replicate (bin x) true))) := PreLab ⊕ m.tm.Λ

private abbrev Cσ (m : TM2ComputableInTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
    (fun x : List Bool => T (List.replicate (bin x) true))) := (Bool × Option Bool) ⊕ m.tm.σ

private def liftMStmt : TM2.Stmt m.tm.Γ m.tm.Λ m.tm.σ → TM2.Stmt (CΓ m) (CΛ m) (Cσ m)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f m.tm.initialState)
        (liftMStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | .inl _ => v)
        (liftMStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | .inl _ => v)
        (liftMStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | .inl _ => v) (liftMStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | .inl _ => false)
        (liftMStmt q₁) (liftMStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | .inl _ => .inr m.tm.main)
  | .halt => .halt

private def preGet (v : Cσ m) : Bool × Option Bool :=
  match v with
  | .inl p => p
  | .inr _ => (false, none)

open Turing.TM2.Stmt in
private def combProg : CΛ m → TM2.Stmt (CΓ m) (CΛ m) (Cσ m)
  | .inl .checkInit =>
    load (fun _ => .inl (false, none)) (goto fun _ => .inl .checkY)
  | .inl .checkY =>
    peek (.inl 0) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 0) (fun _ _ => .inl (false, none)) <|
       pop (.inl 0) (fun _ o => .inl (false, o)) <|
       pop (.inl 0) (fun v _ => v) <|
       branch (fun v => (preGet m v).2.getD false)
         (push (.inl 1) (fun _ => true) <|
          load (fun _ => .inl (false, none)) (goto fun _ => .inl .checkY))
         (load (fun _ => .inl (false, none)) (goto fun _ => .inl .failDrainInp)))
      (load (fun _ => .inl (false, none)) (goto fun _ => .inl .divStart))
  | .inl .failDrainInp =>
    peek (.inl 0) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 0) (fun _ _ => .inl (false, none)) (goto fun _ => .inl .failDrainInp))
      (load (fun _ => .inl (false, none)) (goto fun _ => .inl .failDrainU))
  | .inl .failDrainU =>
    peek (.inl 1) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 1) (fun _ _ => .inl (false, none)) (goto fun _ => .inl .failDrainU))
      (push (.inr m.tm.k₁) (fun _ => m.outputAlphabet.invFun false) <|
       load (fun _ => .inr m.tm.initialState) halt)
  | .inl .divStart =>
    peek (.inl 1) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 1) (fun _ _ => .inl (false, none)) (goto fun _ => .inl .divLoop))
      (load (fun _ => .inl (false, none)) (goto fun _ => .inl .emitX))
  | .inl .divLoop =>
    peek (.inl 1) (fun v o => .inl ((preGet m v).1, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 1) (fun v _ => .inl ((preGet m v).1, none)) <|
       branch (fun v => (preGet m v).1)
         (push (.inl 2) (fun _ => true) <|
          load (fun _ => .inl (false, none)) (goto fun _ => .inl .divLoop))
         (load (fun _ => .inl (true, none)) (goto fun _ => .inl .divLoop)))
      (push (.inl 3) (fun v => (preGet m v).1) <|
       load (fun _ => .inl (false, none)) (goto fun _ => .inl .moveHalf))
  | .inl .moveHalf =>
    peek (.inl 2) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 2) (fun _ _ => .inl (false, none)) <|
       push (.inl 1) (fun _ => true) <|
       goto fun _ => .inl .moveHalf)
      (load (fun _ => .inl (false, none)) (goto fun _ => .inl .divStart))
  | .inl .emitX =>
    peek (.inl 3) (fun _ o => .inl (false, o)) <|
    branch (fun v => (preGet m v).2.isSome)
      (pop (.inl 3) (fun _ o => .inl (false, o)) <|
       push (.inr m.tm.k₀) (fun _ => m.inputAlphabet.invFun false) <|
       push (.inr m.tm.k₀) (fun v => m.inputAlphabet.invFun ((preGet m v).2.getD false)) <|
       push (.inr m.tm.k₀) (fun _ => m.inputAlphabet.invFun true) <|
       load (fun _ => .inl (false, none)) (goto fun _ => .inl .emitX))
      (load (fun _ => .inr m.tm.initialState) (goto fun _ => .inr m.tm.main))
  | .inr l => liftMStmt m (m.tm.m l)

private def combTM : FinTM2 where
  K := CK m
  k₀ := .inl 0
  k₁ := .inr m.tm.k₁
  Γ := CΓ m
  Λ := CΛ m
  main := .inl .checkInit
  σ := Cσ m
  initialState := .inr m.tm.initialState
  m := combProg m

private abbrev CCfg := TM2.Cfg (CΓ m) (CΛ m) (Cσ m)

private def mkPreStk (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    ∀ k : CK m, List (CΓ m k)
  | .inl ⟨0, _⟩ => s0
  | .inl ⟨1, _⟩ => s1
  | .inl ⟨2, _⟩ => s2
  | .inl ⟨3, _⟩ => s3
  | .inr k => sm k

private abbrev empM : ∀ k : m.tm.K, List (m.tm.Γ k) := fun _ => []

private abbrev mkCfg (l : Option (CΛ m)) (v : Cσ m)
    (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) : CCfg m :=
  ⟨l, v, mkPreStk m s0 s1 s2 s3 sm⟩

@[simp] private lemma mkPreStk_0 (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    mkPreStk m s0 s1 s2 s3 sm (.inl 0) = s0 := rfl
@[simp] private lemma mkPreStk_1 (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    mkPreStk m s0 s1 s2 s3 sm (.inl 1) = s1 := rfl
@[simp] private lemma mkPreStk_2 (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    mkPreStk m s0 s1 s2 s3 sm (.inl 2) = s2 := rfl
@[simp] private lemma mkPreStk_3 (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    mkPreStk m s0 s1 s2 s3 sm (.inl 3) = s3 := rfl
@[simp] private lemma mkPreStk_inr (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k))
    (k : m.tm.K) :
    mkPreStk m s0 s1 s2 s3 sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkPreStk_0 {inst : DecidableEq (CK m)}
    (s0 s1 s2 s3 s0' : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    @Function.update (CK m) (fun k => List (CΓ m k)) inst (mkPreStk m s0 s1 s2 s3 sm) (.inl 0) s0' =
    mkPreStk m s0' s1 s2 s3 sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkPreStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · have hne : (Sum.inr k : CK m) ≠ Sum.inl 0 := by intro h; cases h
    simp [Function.update, hne, mkPreStk]

@[simp] private lemma update_mkPreStk_1 {inst : DecidableEq (CK m)}
    (s0 s1 s2 s3 s1' : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    @Function.update (CK m) (fun k => List (CΓ m k)) inst (mkPreStk m s0 s1 s2 s3 sm) (.inl 1) s1' =
    mkPreStk m s0 s1' s2 s3 sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkPreStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · have hne : (Sum.inr k : CK m) ≠ Sum.inl 1 := by intro h; cases h
    simp [Function.update, hne, mkPreStk]

@[simp] private lemma update_mkPreStk_2 {inst : DecidableEq (CK m)}
    (s0 s1 s2 s3 s2' : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    @Function.update (CK m) (fun k => List (CΓ m k)) inst (mkPreStk m s0 s1 s2 s3 sm) (.inl 2) s2' =
    mkPreStk m s0 s1 s2' s3 sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkPreStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · have hne : (Sum.inr k : CK m) ≠ Sum.inl 2 := by intro h; cases h
    simp [Function.update, hne, mkPreStk]

@[simp] private lemma update_mkPreStk_3 {inst : DecidableEq (CK m)}
    (s0 s1 s2 s3 s3' : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    @Function.update (CK m) (fun k => List (CΓ m k)) inst (mkPreStk m s0 s1 s2 s3 sm) (.inl 3) s3' =
    mkPreStk m s0 s1 s2 s3' sm := by
  funext k; rcases k with k | k
  · fin_cases k <;> dsimp only [Function.update, mkPreStk] <;> split_ifs with h <;>
      first | rfl | exact absurd rfl h | cases h
  · have hne : (Sum.inr k : CK m) ≠ Sum.inl 3 := by intro h; cases h
    simp [Function.update, hne, mkPreStk]

@[simp] private lemma update_mkPreStk_inr {inst : DecidableEq (CK m)}
    (s0 s1 s2 s3 : List Bool) (sm : ∀ k : m.tm.K, List (m.tm.Γ k))
    (k : m.tm.K) (v : List (m.tm.Γ k)) :
    @Function.update (CK m) (fun k => List (CΓ m k)) inst (mkPreStk m s0 s1 s2 s3 sm) (.inr k) v =
    mkPreStk m s0 s1 s2 s3 (@Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq sm k v) := by
  funext j; rcases j with j | j
  · fin_cases j <;> simp [Function.update, mkPreStk]
  · dsimp only [Function.update, mkPreStk]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceDIte]
    · have hne : (Sum.inr j : CK m) ≠ Sum.inr k := by intro h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]

private def stepIter (t : ℕ) (c : CCfg m) : Option (CCfg m) :=
  (fun o => Option.bind o (TM2.step (combProg m)))^[t] (some c)

private lemma stepIter_succ (t : ℕ) (c c' : CCfg m) (h : TM2.step (combProg m) c = some c') :
    stepIter m (t + 1) c = stepIter m t c' := by
  simp only [stepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma stepIter_add (t1 t2 : ℕ) (c c1 : CCfg m) (h : stepIter m t1 c = some c1) :
    stepIter m (t1 + t2) c = stepIter m t2 c1 := by
  unfold stepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

/- Lifting `m.tm` execution -/

private def liftMCfg (c : m.tm.Cfg) : CCfg m :=
  ⟨c.l.map Sum.inr, .inr c.var, mkPreStk m [] [] [] [] c.stk⟩

private lemma stepAux_liftMStmt (q : TM2.Stmt m.tm.Γ m.tm.Λ m.tm.σ)
    (v : m.tm.σ) (S : ∀ k : m.tm.K, List (m.tm.Γ k)) :
    TM2.stepAux (liftMStmt m q) (.inr v) (mkPreStk m [] [] [] [] S) =
    liftMCfg m (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftMStmt, TM2.stepAux, mkPreStk_inr, update_mkPreStk_inr]
    have hfun : @Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq S k (f v :: S k) =
        @Function.update m.tm.K (fun k => List (m.tm.Γ k)) (Classical.decEq m.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]
    exact ih v _
  | peek k f q ih =>
    simp only [liftMStmt, TM2.stepAux, mkPreStk_inr]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftMStmt, TM2.stepAux, mkPreStk_inr, update_mkPreStk_inr]
    have hfun : @Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq S k (S k).tail =
        @Function.update m.tm.K (fun k => List (m.tm.Γ k)) (Classical.decEq m.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]
    exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftMStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftMStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    simp [liftMStmt, TM2.stepAux, liftMCfg]
  | halt =>
    simp [liftMStmt, TM2.stepAux, liftMCfg]

private lemma step_liftMCfg (c : m.tm.Cfg) :
    TM2.step (combProg m) (liftMCfg m c) = (m.tm.step c).map (liftMCfg m) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    simp only [liftMCfg, Option.map_some, TM2.step, combProg, FinTM2.step]
    rw [stepAux_liftMStmt]
    rfl

private lemma iter_liftMCfg (t : ℕ) (c : m.tm.Cfg) :
    (fun o => Option.bind o (TM2.step (combProg m)))^[t] (some (liftMCfg m c)) =
    ((fun o => Option.bind o m.tm.step)^[t] (some c)).map (liftMCfg m) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply, Option.bind_some, step_liftMCfg]
    cases hm : m.tm.step c with
    | none =>
      simp only [Option.map_none]
      have hnone1 : ∀ r : ℕ, (fun o => Option.bind o (TM2.step (combProg m)))^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      have hnone2 : ∀ r : ℕ, (fun o => Option.bind o m.tm.step)^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone1, hnone2]; rfl
    | some c' =>
      simp only [Option.map_some]
      exact ih c'

/- Phase 1: Failure path -/

private lemma run_failDrainU (u : List Bool) :
    stepIter m (u.length + 1)
      (mkCfg m (some (.inl .failDrainU)) (.inl (false, none)) [] u [] [] (empM m)) =
    some (haltList (combTM m) (List.map m.outputAlphabet.invFun [false])) := by
  induction u with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ m 0 _ _ ?_
    simp only [TM2.step, combProg, TM2.stepAux, preGet, mkPreStk_1,
      List.head?_nil, Option.isSome_none, cond_false, update_mkPreStk_inr, mkPreStk_inr]
    congr 1
    dsimp only [haltList, combTM]
    congr 1
    funext k; rcases k with k | k
    · fin_cases k <;> simp [mkPreStk]
    · by_cases hk : k = m.tm.k₁
      · subst hk; simp [mkPreStk, empM]; rfl
      · have hne : (Sum.inr k : CK m) ≠ Sum.inr m.tm.k₁ := by intro h; injection h with h; exact hk h
        simp [mkPreStk, hk, hne]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ m (t.length + 1) _ (mkCfg m (some (.inl .failDrainU)) (.inl (false, none)) [] t [] [] (empM m))]
    · exact ih
    · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet]

private lemma run_failDrainInp (s0 s1 : List Bool) :
    stepIter m (s0.length + 1)
      (mkCfg m (some (.inl .failDrainInp)) (.inl (false, none)) s0 s1 [] [] (empM m)) =
    some (mkCfg m (some (.inl .failDrainU)) (.inl (false, none)) [] s1 [] [] (empM m)) := by
  induction s0 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ m 0 _ _ ?_
    simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ m (t.length + 1) _ (mkCfg m (some (.inl .failDrainInp)) (.inl (false, none)) t s1 [] [] (empM m))]
    · exact ih
    · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet]

/- Phase 1: checkY -/

private lemma run_checkY_allTrue (y : List Bool) (k : ℕ) (hAll : ∀ b ∈ y, b = true) :
    stepIter m (y.length + 1)
      (mkCfg m (some (.inl .checkY)) (.inl (false, none))
        (bitEncode y) (List.replicate k true) [] [] (empM m)) =
    some (mkCfg m (some (.inl .divStart)) (.inl (false, none))
      [] (List.replicate (y.length + k) true) [] [] (empM m)) := by
  induction y generalizing k with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ m 0 _ _ ?_
    simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, bitEncode_list_nil]
  | cons b t ih =>
    have hb : b = true := hAll b List.mem_cons_self
    subst hb
    have ht : ∀ b' ∈ t, b' = true := fun b' hb' => hAll b' (List.mem_cons_of_mem _ hb')
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ m (t.length + 1) _ (mkCfg m (some (.inl .checkY)) (.inl (false, none))
        (bitEncode t) (List.replicate (k + 1) true) [] [] (empM m))]
    · rw [ih (k + 1) ht]
      congr 2
      have hadd : t.length + (k + 1) = t.length + 1 + k := by omega
      rw [hadd]
    · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, bitEncode_list_cons,
        List.replicate_succ]

private lemma run_checkY_hasFalse (y : List Bool) (k : ℕ) (hHas : ∃ b ∈ y, b = false) :
    ∃ (t : ℕ) (s0 : List Bool) (k' : ℕ),
      t ≤ y.length + 1 ∧ s0.length ≤ 3 * y.length ∧ k' ≤ y.length + k ∧
      stepIter m t
        (mkCfg m (some (.inl .checkY)) (.inl (false, none))
          (bitEncode y) (List.replicate k true) [] [] (empM m)) =
      some (mkCfg m (some (.inl .failDrainInp)) (.inl (false, none))
        s0 (List.replicate k' true) [] [] (empM m)) := by
  induction y generalizing k with
  | nil =>
    obtain ⟨b, hb, _⟩ := hHas
    cases hb
  | cons b t ih =>
    cases b with
    | false =>
      refine ⟨1, bitEncode t, k, by simp, ?_, by simp, ?_⟩
      · rw [bitEncode_list_len, List.length_cons]; omega
      · refine stepIter_succ m 0 _ _ ?_
        simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, bitEncode_list_cons]
    | true =>
      have ht : ∃ b' ∈ t, b' = false := by
        obtain ⟨b', hb', hbf⟩ := hHas
        rcases List.mem_cons.mp hb' with rfl | hb'
        · cases hbf
        · exact ⟨b', hb', hbf⟩
      obtain ⟨t', s0, k', ht', hs0, hk', hrun⟩ := ih (k + 1) ht
      refine ⟨t' + 1, s0, k', by simp; omega, by simp; omega, by simp; omega, ?_⟩
      rw [stepIter_succ m t' _ (mkCfg m (some (.inl .checkY)) (.inl (false, none))
          (bitEncode t) (List.replicate (k + 1) true) [] [] (empM m))]
      · exact hrun
      · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, bitEncode_list_cons,
          List.replicate_succ]

/- Phase 1: Unary to bijective base-2 (`divLoop`, `moveHalf`, `divStart`) -/

private lemma run_divLoop (n h : ℕ) (par : Bool) (xrev : List Bool) :
    stepIter m (n + 1)
      (mkCfg m (some (.inl .divLoop)) (.inl (par, none))
        [] (List.replicate n true) (List.replicate h true) xrev (empM m)) =
    some (mkCfg m (some (.inl .moveHalf)) (.inl (false, none))
      [] [] (List.replicate (h + (n + cond par 1 0) / 2) true)
      (decide ((n + cond par 1 0) % 2 = 1) :: xrev) (empM m)) := by
  induction n generalizing h par with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine stepIter_succ m 0 _ _ ?_
    cases par <;> simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet]
  | succ n ih =>
    cases par with
    | false =>
      rw [stepIter_succ m (n + 1) _ (mkCfg m (some (.inl .divLoop)) (.inl (true, none))
          [] (List.replicate n true) (List.replicate h true) xrev (empM m))]
      · rw [ih h true]
        simp only [cond_false, cond_true, add_zero]
      · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, List.replicate_succ]
    | true =>
      rw [stepIter_succ m (n + 1) _ (mkCfg m (some (.inl .divLoop)) (.inl (false, none))
          [] (List.replicate n true) (List.replicate (h + 1) true) xrev (empM m))]
      · rw [ih (h + 1) false]
        congr 2
        · simp only [cond_false, cond_true, add_zero]
          have hdiv : h + 1 + n / 2 = h + (n + 1 + 1) / 2 := by omega
          rw [hdiv]
        · simp only [cond_false, cond_true, add_zero]
          have hmod : n % 2 = (n + 1 + 1) % 2 := by omega
          rw [hmod]
      · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, List.replicate_succ]

private lemma run_moveHalf (h u : ℕ) (xrev : List Bool) :
    stepIter m (h + 1)
      (mkCfg m (some (.inl .moveHalf)) (.inl (false, none))
        [] (List.replicate u true) (List.replicate h true) xrev (empM m)) =
    some (mkCfg m (some (.inl .divStart)) (.inl (false, none))
      [] (List.replicate (h + u) true) [] xrev (empM m)) := by
  induction h generalizing u with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine stepIter_succ m 0 _ _ ?_
    simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet]
  | succ h ih =>
    rw [stepIter_succ m (h + 1) _ (mkCfg m (some (.inl .moveHalf)) (.inl (false, none))
        [] (List.replicate (u + 1) true) (List.replicate h true) xrev (empM m))]
    · rw [ih (u + 1)]
      congr 2
      have hadd : h + (u + 1) = h + 1 + u := by omega
      rw [hadd]
    · simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, List.replicate_succ]

private lemma run_divStart (n : ℕ) (xrev : List Bool) :
    ∃ t ≤ 6 * n + 1,
      stepIter m t
        (mkCfg m (some (.inl .divStart)) (.inl (false, none))
          [] (List.replicate n true) [] xrev (empM m)) =
      some (mkCfg m (some (.inl .emitX)) (.inl (false, none))
        [] [] [] ((unbin n).reverse ++ xrev) (empM m)) := by
  induction n using Nat.strong_induction_on generalizing xrev with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      refine stepIter_succ m 0 _ _ ?_
      simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, unbin]
    | succ n =>
      have hstep0 : TM2.step (combProg m)
          (mkCfg m (some (.inl .divStart)) (.inl (false, none))
            [] (List.replicate (n + 1) true) [] xrev (empM m)) =
        some (mkCfg m (some (.inl .divLoop)) (.inl (false, none))
          [] (List.replicate n true) [] xrev (empM m)) := by
        simp [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, List.replicate_succ]
      have hdiv := run_divLoop m n 0 false xrev
      simp only [List.replicate_zero, cond_false, add_zero, zero_add] at hdiv
      have hmove := run_moveHalf m (n / 2) 0 (decide (n % 2 = 1) :: xrev)
      simp only [List.replicate_zero, add_zero] at hmove
      have hsub : n / 2 < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n 2)
      obtain ⟨trest, htrest, hrestRun⟩ := ih (n / 2) hsub (decide (n % 2 = 1) :: xrev)
      have h01 : stepIter m (n + 2)
          (mkCfg m (some (.inl .divStart)) (.inl (false, none))
            [] (List.replicate (n + 1) true) [] xrev (empM m)) =
        some (mkCfg m (some (.inl .moveHalf)) (.inl (false, none))
          [] [] (List.replicate (n / 2) true) (decide (n % 2 = 1) :: xrev) (empM m)) := by
        rw [show n + 2 = (n + 1) + 1 from rfl]
        rw [stepIter_succ m (n + 1) _ _ hstep0]
        exact hdiv
      have h02 := stepIter_add m (n + 2) (n / 2 + 1) _ _ h01
      rw [hmove] at h02
      have h03 := stepIter_add m _ trest _ _ h02
      rw [hrestRun] at h03
      refine ⟨n + 2 + (n / 2 + 1) + trest, by omega, ?_⟩
      simpa only [unbin, List.reverse_cons, List.append_assoc, List.singleton_append] using h03

/- Phase 1: Emitting `bitEncode x` onto `m.tm.k₀` -/

private lemma run_emitX (xrev : List Bool) (acc : List Bool) :
    stepIter m (xrev.length + 1)
      (mkCfg m (some (.inl .emitX)) (.inl (false, none))
        [] [] [] xrev
        (@Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq (empM m) m.tm.k₀
          (List.map m.inputAlphabet.invFun acc))) =
    some (liftMCfg m (initList m.tm
      (List.map m.inputAlphabet.invFun (bitEncode xrev.reverse ++ acc)))) := by
  induction xrev generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, bitEncode_list_nil, List.nil_append]
    refine stepIter_succ m 0 _ _ ?_
    simp only [TM2.step, combProg, TM2.stepAux, preGet, mkPreStk_3,
      List.head?_nil, Option.isSome_none, cond_false]
    congr 1
    dsimp only [liftMCfg, initList]
    congr 1
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · simp only [mkPreStk_inr, Function.update]
      split_ifs with h
      · subst h; rfl
      · rfl
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ m (t.length + 1) _ (mkCfg m (some (.inl .emitX)) (.inl (false, none))
        [] [] [] t
        (@Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq (empM m) m.tm.k₀
          (List.map m.inputAlphabet.invFun (true :: b :: false :: acc))))]
    · rw [ih (true :: b :: false :: acc)]
      congr 2
      have henc : bitEncode (b :: t).reverse ++ acc = bitEncode t.reverse ++ (true :: b :: false :: acc) := by
        rw [List.reverse_cons]
        have happ : ∀ u v : List Bool, bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
          intro u v; induction u with
          | nil => rfl
          | cons c cs ihu =>
            rw [List.cons_append, bitEncode_list_cons, bitEncode_list_cons, ihu]
            rfl
        rw [happ, bitEncode_list_cons, bitEncode_list_nil, List.append_assoc]
        rfl
      rw [henc]
    · simp only [TM2.step, combProg, TM2.stepAux, mkCfg, preGet, mkPreStk_3,
        List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
        update_mkPreStk_3, mkPreStk_inr, update_mkPreStk_inr, List.tail_cons]
      congr 2
      funext k; rcases k with k | k
      · fin_cases k <;> rfl
      · simp only [mkPreStk_inr, Function.update]
        split_ifs with h
        · subst h; simp
        · rfl

private lemma initList_combTM (y : List Bool) :
    initList (combTM m) (List.map (Equiv.refl Bool).invFun (bitEncode y)) =
    mkCfg m (some (.inl .checkInit)) (.inr m.tm.initialState) (bitEncode y) [] [] [] (empM m) := by
  dsimp only [initList, combTM, mkCfg]
  congr 1
  funext k; rcases k with k | k
  · fin_cases k <;> simp [mkPreStk]
  · simp [mkPreStk]

private lemma liftMCfg_haltList (b : Bool) :
    liftMCfg m (haltList m.tm (List.map m.outputAlphabet.invFun (bitEncode b))) =
    (haltList (combTM m) (List.map m.outputAlphabet.invFun (bitEncode b)) : CCfg m) := by
  dsimp only [liftMCfg, haltList, combTM]
  congr 1
  funext k; rcases k with k | k
  · fin_cases k <;> simp [mkPreStk]
  · by_cases hk : k = m.tm.k₁
    · subst hk; simp [mkPreStk]
    · have hne : (Sum.inr k : CK m) ≠ Sum.inr m.tm.k₁ := by intro h; injection h with h; exact hk h
      simp [mkPreStk, hk, hne]

private lemma comb_exists_steps (C : ℕ)
    (hTally : ∀ y : List Bool, T y = true → ∀ b ∈ y, b = true)
    (htime : ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C))
    (y : List Bool) :
    ∃ t : ℕ,
      (fun o => Option.bind o (combTM m).step)^[t]
        (some (initList (combTM m) (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode y)))) =
      (Option.map (haltList (combTM m)))
        (some (List.map m.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding : Encoding Bool Bool).encode (T y)))) ∧
      t ≤ (Polynomial.C 10 * Polynomial.X + Polynomial.C 10 +
          Polynomial.C (2 ^ C) * (Polynomial.X + 1) ^ (3 * C)).eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode y).length := by
  have hleny : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode y).length =
      3 * y.length := bitEncode_list_len y
  have hinitStep : TM2.step (combProg m)
      (mkCfg m (some (.inl .checkInit)) (.inr m.tm.initialState) (bitEncode y) [] [] [] (empM m)) =
    some (mkCfg m (some (.inl .checkY)) (.inl (false, none)) (bitEncode y) [] [] [] (empM m)) := by
    simp [TM2.step, combProg, TM2.stepAux, mkCfg]
  have hpoly : (Polynomial.C 10 * Polynomial.X + Polynomial.C 10 +
      Polynomial.C (2 ^ C) * (Polynomial.X + 1) ^ (3 * C)).eval (3 * y.length) =
      30 * y.length + 10 + 2 ^ C * (3 * y.length + 1) ^ (3 * C) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    ring
  by_cases hAll : ∀ b ∈ y, b = true
  · -- Tally string: `y = List.replicate y.length true`
    have hy_eq : y = List.replicate y.length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hAll⟩
    set x := unbin y.length
    have hbinx : bin x = y.length := bin_unbin y.length
    have hTy : T y = T (List.replicate (bin x) true) := by
      rw [hbinx, ← hy_eq]
    have hcheck := run_checkY_allTrue m y 0 hAll
    simp only [List.replicate_zero, add_zero] at hcheck
    obtain ⟨tdiv, htdiv, hdivRun⟩ := run_divStart m y.length []
    simp only [List.append_nil] at hdivRun
    have hemit := run_emitX m x.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.map_nil] at hemit
    have hemp_upd : @Function.update m.tm.K (fun k => List (m.tm.Γ k)) m.tm.kDecidableEq
        (empM m) m.tm.k₀ [] = empM m := by
      funext k; dsimp only [Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
    rw [hemp_upd] at hemit
    have hmout := m.outputsFun x
    have hmlift := iter_liftMCfg m hmout.steps (initList m.tm (List.map m.inputAlphabet.invFun (bitEncode x)))
    have hmevals : (fun o => Option.bind o m.tm.step)^[hmout.steps]
        (some (initList m.tm (List.map m.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList m.tm (List.map m.outputAlphabet.invFun (bitEncode (T (List.replicate (bin x) true))))) :=
      hmout.evals_in_steps
    rw [hmevals] at hmlift
    simp only [Option.map_some] at hmlift
    rw [liftMCfg_haltList] at hmlift
    have h01 : stepIter m (y.length + 2)
        (mkCfg m (some (.inl .checkInit)) (.inr m.tm.initialState) (bitEncode y) [] [] [] (empM m)) =
      some (mkCfg m (some (.inl .divStart)) (.inl (false, none))
        [] (List.replicate y.length true) [] [] (empM m)) := by
      rw [show y.length + 2 = (y.length + 1) + 1 from rfl]
      rw [stepIter_succ m (y.length + 1) _ _ hinitStep]
      exact hcheck
    have h02 := stepIter_add m (y.length + 2) tdiv _ _ h01
    rw [hdivRun] at h02
    have h03 := stepIter_add m _ (x.length + 1) _ _ h02
    rw [hemit] at h03
    have h04 := stepIter_add m _ hmout.steps _ _ h03
    change stepIter m (y.length + 2 + tdiv + (x.length + 1) + hmout.steps) _ =
      (fun o => Option.bind o (TM2.step (combProg m)))^[hmout.steps]
        (some (liftMCfg m (initList m.tm (List.map m.inputAlphabet.invFun (bitEncode x))))) at h04
    rw [hmlift] at h04
    refine ⟨y.length + 2 + tdiv + (x.length + 1) + hmout.steps, ?_, ?_⟩
    · simp only [Option.map_some]
      change stepIter m _
          (initList (combTM m) (List.map (Equiv.refl Bool).invFun (bitEncode y))) =
        some (haltList (combTM m) (List.map m.outputAlphabet.invFun (bitEncode (T y))))
      rw [initList_combTM, hTy]
      exact h04
    · rw [hleny, hpoly]
      have hxlen : x.length ≤ y.length := unbin_len_le y.length
      have h2pow : 2 ^ x.length ≤ y.length + 1 := two_pow_unbin_len y.length
      have hmsteps : hmout.steps ≤ 2 ^ C * (3 * y.length + 1) ^ (3 * C) := by
        have h1 : hmout.steps ≤ m.time (3 * x.length) :=
          le_trans hmout.steps_le_m (le_of_eq (congrArg m.time (bitEncode_list_len x)))
        have h2 : m.time (3 * x.length) ≤ 2 ^ (C * (3 * x.length) + C) := htime (3 * x.length)
        have h3 : 2 ^ (C * (3 * x.length) + C) = 2 ^ C * (2 ^ x.length) ^ (3 * C) := by
          rw [pow_add, mul_comm (2 ^ (C * (3 * x.length))),
            show C * (3 * x.length) = x.length * (3 * C) by ring, pow_mul]
        have h4 : (2 ^ x.length) ^ (3 * C) ≤ (3 * y.length + 1) ^ (3 * C) :=
          Nat.pow_le_pow_left (by omega) (3 * C)
        calc hmout.steps ≤ m.time (3 * x.length) := h1
          _ ≤ 2 ^ (C * (3 * x.length) + C) := h2
          _ = 2 ^ C * (2 ^ x.length) ^ (3 * C) := h3
          _ ≤ 2 ^ C * (3 * y.length + 1) ^ (3 * C) := Nat.mul_le_mul_left _ h4
      omega
  · -- Non-tally string: `∃ b ∈ y, b = false`, so `T y = false`
    push Not at hAll
    obtain ⟨b, hby, hbn⟩ := hAll
    have hbf : b = false := Bool.eq_false_iff.mpr hbn
    have hTy : T y = false := by
      cases hty : T y
      · rfl
      · exact absurd (hTally y hty b hby) hbn
    obtain ⟨tc, s0, k', htc, hs0, hk', hcheckRun⟩ :=
      run_checkY_hasFalse m y 0 ⟨b, hby, hbf⟩
    simp only [List.replicate_zero, add_zero] at hcheckRun hk'
    have h01 : stepIter m (tc + 1)
        (mkCfg m (some (.inl .checkInit)) (.inr m.tm.initialState) (bitEncode y) [] [] [] (empM m)) =
      some (mkCfg m (some (.inl .failDrainInp)) (.inl (false, none))
        s0 (List.replicate k' true) [] [] (empM m)) := by
      rw [stepIter_succ m tc _ _ hinitStep]
      exact hcheckRun
    have h02 := stepIter_add m (tc + 1) (s0.length + 1) _ _ h01
    rw [run_failDrainInp] at h02
    have h03 := stepIter_add m _ ((List.replicate k' true).length + 1) _ _ h02
    rw [run_failDrainU] at h03
    refine ⟨tc + 1 + (s0.length + 1) + ((List.replicate k' true).length + 1), ?_, ?_⟩
    · simp only [Option.map_some]
      change stepIter m _
          (initList (combTM m) (List.map (Equiv.refl Bool).invFun (bitEncode y))) =
        some (haltList (combTM m) (List.map m.outputAlphabet.invFun (bitEncode (T y))))
      rw [initList_combTM, hTy, bitEncode_bool]
      exact h03
    · rw [hleny, hpoly, List.length_replicate]
      have : 0 ≤ 2 ^ C * (3 * y.length + 1) ^ (3 * C) := Nat.zero_le _
      omega

private noncomputable def combComputableInPolyTime (C : ℕ)
    (hTally : ∀ y : List Bool, T y = true → ∀ b ∈ y, b = true)
    (htime : ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)) :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T where
  tm := combTM m
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := m.outputAlphabet
  time := Polynomial.C 10 * Polynomial.X + Polynomial.C 10 +
    Polynomial.C (2 ^ C) * (Polynomial.X + 1) ^ (3 * C)
  outputsFun y :=
    { steps := (comb_exists_steps m C hTally htime y).choose
      evals_in_steps := (comb_exists_steps m C hTally htime y).choose_spec.1
      steps_le_m := (comb_exists_steps m C hTally htime y).choose_spec.2 }

end Machine

end OMA.PneNPR16H3R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H3 :=
  fun _ C m hTally htime => ⟨OMA.PneNPR16H3R1H3.combComputableInPolyTime m C hTally htime⟩
