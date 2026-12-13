import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1
import Mathlib

/-!
Baseline polynomial-time proof system for every inhabited `coNP` language
(`OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H1`), constructed via a fuel-clocked
exact polynomial-degree evaluator and bijective base-2 brute-force witness enumerator.
-/

namespace CoNPProofSystem

open ComplexityTheory BitstringEncoding Turing

/- ### Part 1: Step-combinators, bijective base-2 word enumeration, and `F₀` -/

private lemma rIn_refl {α : Type} {f : α → Option α} (a : α) :
    ∃ n ≤ 0, (flip bind f)^[n] (some a) = some a :=
  ⟨0, le_rfl, rfl⟩

private lemma rIn_single {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_flip_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

/-- Bijective base-2 successor on `List Bool`, enumerating all words in length-lex order. -/
private def nextWord : List Bool → List Bool
  | [] => [false]
  | false :: ws => true :: ws
  | true :: ws => false :: nextWord ws

/-- Bijective base-2 index of a word: `[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, ... -/
private def wordIndex : List Bool → ℕ
  | [] => 0
  | b :: ws => (if b then 2 else 1) + 2 * wordIndex ws

private lemma wordIndex_nextWord (w : List Bool) : wordIndex (nextWord w) = wordIndex w + 1 := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    cases b
    · simp [nextWord, wordIndex]; omega
    · simp [nextWord, wordIndex, ih]; omega

private lemma wordIndex_iterate_nextWord (j : ℕ) (w : List Bool) :
    wordIndex (nextWord^[j] w) = wordIndex w + j := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, wordIndex_nextWord]
    omega

private lemma wordIndex_injective : Function.Injective wordIndex := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [wordIndex] at h
      cases b <;> simp at h <;> omega
  | cons b us ih =>
    cases v with
    | nil =>
      simp only [wordIndex] at h
      cases b <;> simp at h
    | cons c vs =>
      simp only [wordIndex] at h
      cases b <;> cases c <;> simp at h
      · exact congrArg (false :: ·) (ih (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by omega))

private lemma wordIndex_bounds (w : List Bool) :
    2 ^ w.length - 1 ≤ wordIndex w ∧ wordIndex w < 2 ^ (w.length + 1) - 1 := by
  induction w with
  | nil => simp [wordIndex]
  | cons b ws ih =>
    have hpow : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ^ (ws.length + 1) = 2 * 2 ^ ws.length := by rw [pow_succ]; ring
    have hpow3 : 2 ^ (ws.length + 2) = 2 * 2 ^ (ws.length + 1) := by rw [pow_succ]; ring
    simp only [List.length_cons, wordIndex]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma wordIndex_replicate_true (k : ℕ) :
    wordIndex (List.replicate k true) = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => simp [wordIndex]
  | succ k ih =>
    have hpow : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    simp only [List.replicate_succ, wordIndex, ↓reduceIte, ih]
    omega

private lemma nextWord_length_le_of_lt {m j : ℕ} (hj : j < 2 ^ (m + 1) - 1) :
    (nextWord^[j] []).length ≤ m := by
  have hidx : wordIndex (nextWord^[j] []) = j := by
    rw [wordIndex_iterate_nextWord]; simp [wordIndex]
  have hb := (wordIndex_bounds (nextWord^[j] [])).1
  rw [hidx] at hb
  by_contra hgt
  have hle : m + 1 ≤ (nextWord^[j] []).length := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
  omega

private lemma exists_iterate_nextWord {m : ℕ} {w : List Bool} (hw : w.length ≤ m) :
    ∃ j < 2 ^ (m + 1) - 1, nextWord^[j] [] = w := by
  have hb := (wordIndex_bounds w).2
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨wordIndex w, by omega, wordIndex_injective ?_⟩
  rw [wordIndex_iterate_nextWord]; simp [wordIndex]

private lemma nextWord_eq_replicate_true_iff {m j : ℕ} (_hj : j < 2 ^ (m + 1) - 1) :
    (nextWord^[j] [] = List.replicate m true) ↔ j = 2 ^ (m + 1) - 2 := by
  have hpow : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro h
    have hi := congrArg wordIndex h
    rw [wordIndex_iterate_nextWord, wordIndex_replicate_true] at hi
    simp only [wordIndex, zero_add] at hi
    exact hi
  · intro h
    apply wordIndex_injective
    rw [wordIndex_iterate_nextWord, wordIndex_replicate_true, h]
    simp [wordIndex]

/-- Exact fuel consumed while evaluating `p.eval n` via repeated multiplication by `n`. -/
private def polyFuel (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), ∑ r ∈ Finset.range k, p.coeff k * n ^ (r + 1)

/-- Fuel-clocked brute-force baseline proof system for a `coNP` language with verifier `R` and bound `p`. -/
private def baselineF (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (a : List Bool)
    (v : List Bool) : List Bool :=
  match undelimit v with
  | none => a
  | some (x, pad) =>
    let m := p.eval x.length
    if polyFuel p x.length + (2 ^ (m + 1) - 1) ≤ pad.length ∧
        ∀ j < 2 ^ (m + 1) - 1, R (x, nextWord^[j] []) = false then
      x
    else
      a

private lemma baselineF_spec {L : DecisionProblem} {p : Polynomial ℕ}
    {R : List Bool × List Bool → Bool} {a : List Bool}
    (ha : L a = true)
    (hspec : ∀ x, L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false)
    (x : List Bool) :
    L x = true ↔ ∃ v, baselineF p R a v = x := by
  constructor
  · intro hx
    let m := p.eval x.length
    let pad := List.replicate (polyFuel p x.length + (2 ^ (m + 1) - 1)) false
    refine ⟨delimit x ++ pad, ?_⟩
    simp only [baselineF, undelimit_delimit]
    have hlen : polyFuel p x.length + (2 ^ (m + 1) - 1) ≤ pad.length := by simp [pad]
    have hall : ∀ j < 2 ^ (m + 1) - 1, R (x, nextWord^[j] []) = false := fun j hj =>
      (hspec x).mp hx _ (nextWord_length_le_of_lt hj)
    exact if_pos ⟨hlen, hall⟩
  · rintro ⟨v, rfl⟩
    unfold baselineF
    cases h : undelimit v with
    | none => exact ha
    | some xp =>
      rcases xp with ⟨x, pad⟩
      dsimp only
      split_ifs with hc
      · rw [hspec x]
        intro w hw
        obtain ⟨j, hj, rfl⟩ := exists_iterate_nextWord hw
        exact hc.2 j hj
      · exact ha

/- ### Part 2: `FinTM2` construction for `baselineF` -/

private inductive AuxK : Type
  | io
  | xStk
  | xTmp
  | wStk
  | wTmp
  | padStk
  | mStk
  | tStk
  | tTmp
  deriving DecidableEq

private def auxKToFin : AuxK → Fin 9
  | .io => 0
  | .xStk => 1
  | .xTmp => 2
  | .wStk => 3
  | .wTmp => 4
  | .padStk => 5
  | .mStk => 6
  | .tStk => 7
  | .tTmp => 8

private def finToAuxK : Fin 9 → AuxK
  | ⟨0, _⟩ => .io
  | ⟨1, _⟩ => .xStk
  | ⟨2, _⟩ => .xTmp
  | ⟨3, _⟩ => .wStk
  | ⟨4, _⟩ => .wTmp
  | ⟨5, _⟩ => .padStk
  | ⟨6, _⟩ => .mStk
  | ⟨7, _⟩ => .tStk
  | ⟨8, _⟩ => .tTmp

private instance : Fintype AuxK :=
  Fintype.ofEquiv (Fin 9)
    { toFun := finToAuxK
      invFun := auxKToFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private abbrev auxG : AuxK → Type
  | .io => Bool
  | .xStk => Bool
  | .xTmp => Bool
  | .wStk => Bool
  | .wTmp => Bool
  | .padStk => Unit
  | .mStk => Unit
  | .tStk => Unit
  | .tTmp => Unit

private inductive CtrlΛ (d : ℕ) : Type
  | parseTag
  | revX
  | unpackPad
  | termInit (k : Fin (d + 1))
  | mulCheck (k : Fin (d + 1)) (r : Fin (d + 1))
  | mulOuter (k : Fin (d + 1)) (r : Fin (d + 1))
  | mulScan (k : Fin (d + 1)) (r : Fin (d + 1))
  | mulRestore (k : Fin (d + 1)) (r : Fin (d + 1))
  | mulMove (k : Fin (d + 1)) (r : Fin (d + 1))
  | termAdd (k : Fin (d + 1))
  | enumCheckFuel
  | loadWRev
  | loadWPush
  | loadXRev
  | loadXPush
  | afterMR
  | nextWCarry
  | nextWOverflow
  | nextWRestore
  | succeedClearW
  | succeedClearPad
  | succeedRevX
  | succeedWrite
  | abortClear (j : Fin 9)
  | abortWrite
  deriving DecidableEq

private def ctrlΛEquiv (d : ℕ) :
    CtrlΛ d ≃
      (Fin 17 ⊕ Fin 9) ⊕ ((Fin 2 × Fin (d + 1)) ⊕ (Fin 5 × Fin (d + 1) × Fin (d + 1))) where
  toFun
    | .parseTag => .inl (.inl 0)
    | .revX => .inl (.inl 1)
    | .unpackPad => .inl (.inl 2)
    | .enumCheckFuel => .inl (.inl 3)
    | .loadWRev => .inl (.inl 4)
    | .loadWPush => .inl (.inl 5)
    | .loadXRev => .inl (.inl 6)
    | .loadXPush => .inl (.inl 7)
    | .afterMR => .inl (.inl 8)
    | .nextWCarry => .inl (.inl 9)
    | .nextWOverflow => .inl (.inl 10)
    | .nextWRestore => .inl (.inl 11)
    | .succeedClearW => .inl (.inl 12)
    | .succeedClearPad => .inl (.inl 13)
    | .succeedRevX => .inl (.inl 14)
    | .succeedWrite => .inl (.inl 15)
    | .abortWrite => .inl (.inl 16)
    | .abortClear j => .inl (.inr j)
    | .termInit k => .inr (.inl (0, k))
    | .termAdd k => .inr (.inl (1, k))
    | .mulCheck k r => .inr (.inr (0, k, r))
    | .mulOuter k r => .inr (.inr (1, k, r))
    | .mulScan k r => .inr (.inr (2, k, r))
    | .mulRestore k r => .inr (.inr (3, k, r))
    | .mulMove k r => .inr (.inr (4, k, r))
  invFun
    | .inl (.inl ⟨0, _⟩) => .parseTag
    | .inl (.inl ⟨1, _⟩) => .revX
    | .inl (.inl ⟨2, _⟩) => .unpackPad
    | .inl (.inl ⟨3, _⟩) => .enumCheckFuel
    | .inl (.inl ⟨4, _⟩) => .loadWRev
    | .inl (.inl ⟨5, _⟩) => .loadWPush
    | .inl (.inl ⟨6, _⟩) => .loadXRev
    | .inl (.inl ⟨7, _⟩) => .loadXPush
    | .inl (.inl ⟨8, _⟩) => .afterMR
    | .inl (.inl ⟨9, _⟩) => .nextWCarry
    | .inl (.inl ⟨10, _⟩) => .nextWOverflow
    | .inl (.inl ⟨11, _⟩) => .nextWRestore
    | .inl (.inl ⟨12, _⟩) => .succeedClearW
    | .inl (.inl ⟨13, _⟩) => .succeedClearPad
    | .inl (.inl ⟨14, _⟩) => .succeedRevX
    | .inl (.inl ⟨15, _⟩) => .succeedWrite
    | .inl (.inl ⟨16, _⟩) => .abortWrite
    | .inl (.inl ⟨_ + 17, h⟩) => absurd h (by omega)
    | .inl (.inr j) => .abortClear j
    | .inr (.inl (⟨0, _⟩, k)) => .termInit k
    | .inr (.inl (⟨1, _⟩, k)) => .termAdd k
    | .inr (.inl (⟨_ + 2, h⟩, _)) => absurd h (by omega)
    | .inr (.inr (⟨0, _⟩, k, r)) => .mulCheck k r
    | .inr (.inr (⟨1, _⟩, k, r)) => .mulOuter k r
    | .inr (.inr (⟨2, _⟩, k, r)) => .mulScan k r
    | .inr (.inr (⟨3, _⟩, k, r)) => .mulRestore k r
    | .inr (.inr (⟨4, _⟩, k, r)) => .mulMove k r
    | .inr (.inr (⟨_ + 5, h⟩, _, _)) => absurd h (by omega)
  left_inv q := by cases q <;> rfl
  right_inv s := by
    rcases s with (j | j) | (⟨i, k⟩ | ⟨i, k, r⟩)
    · fin_cases j <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private instance (d : ℕ) : Fintype (CtrlΛ d) :=
  Fintype.ofEquiv _ (ctrlΛEquiv d).symm

/-- Encoding helper: `bitEncode` of a list of booleans pushed in reverse onto an accumulator. -/
private lemma bitEncode_cons_bool (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_nil_bool : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_pair_bool (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma delimit_bitEncode_nil :
    delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma bitEncode_bool_val (b : Bool) : bitEncode b = [b] := rfl

/- ### Part 3: Machine construction and step-by-step verification -/

private structure MachCtx where
  p : Polynomial ℕ
  R : List Bool × List Bool → Bool
  a : List Bool
  M : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
    (BitstringEncoding.toEncoding (α := Bool)).encode
    R

namespace MachCtx

noncomputable section

variable (C : MachCtx)

private abbrev d : ℕ := C.p.natDegree
private abbrev KN : Type := AuxK ⊕ C.M.tm.K
private abbrev GN : C.KN → Type := fun k => Sum.casesOn (motive := fun _ => Type) k auxG C.M.tm.Γ
private abbrev ΛN : Type := CtrlΛ C.d ⊕ C.M.tm.Λ
private abbrev σN : Type := Option Bool × C.M.tm.σ

private def liftStmt : TM2.Stmt C.M.tm.Γ C.M.tm.Λ C.M.tm.σ → TM2.Stmt C.GN C.ΛN C.σN :=
  @TM2.Stmt.rec C.M.tm.K C.M.tm.Γ C.M.tm.Λ C.M.tm.σ
    (fun _ => TM2.Stmt C.GN C.ΛN C.σN)
    (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.2) ih)
    (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) ih)
    (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) ih)
    (fun f _ ih => TM2.Stmt.load (fun v => (v.1, f v.2)) ih)
    (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.2) ih₁ ih₂)
    (fun f => TM2.Stmt.goto (fun v => Sum.inr (f v.2)))
    (TM2.Stmt.goto (fun _ => Sum.inl CtrlΛ.afterMR))

private def pushUnits : ℕ → TM2.Stmt C.GN C.ΛN C.σN → TM2.Stmt C.GN C.ΛN C.σN
  | 0, st => st
  | n + 1, st => TM2.Stmt.push (Sum.inl AuxK.tStk) (fun _ => ()) (pushUnits n st)

private def writeIO : List Bool → TM2.Stmt C.GN C.ΛN C.σN
  | [] => TM2.Stmt.halt
  | b :: bs => TM2.Stmt.push (Sum.inl AuxK.io) (fun _ => b) (writeIO bs)

private def prog : C.ΛN → TM2.Stmt C.GN C.ΛN C.σN
  | Sum.inr l => C.liftStmt (C.M.tm.m l)
  | Sum.inl CtrlΛ.parseTag =>
    TM2.Stmt.pop (Sum.inl AuxK.io) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (Sum.inl AuxK.io) (fun v o => (o, v.2)) <|
          TM2.Stmt.pop (Sum.inl AuxK.io) (fun v _ => v) <|
            TM2.Stmt.branch (fun v => v.1 == some true)
              (TM2.Stmt.pop (Sum.inl AuxK.io) (fun v o => (o, v.2)) <|
                TM2.Stmt.branch (fun v => v.1.isSome)
                  (TM2.Stmt.pop (Sum.inl AuxK.io) (fun v o => (o, v.2)) <|
                    TM2.Stmt.pop (Sum.inl AuxK.io) (fun v _ => v) <|
                      TM2.Stmt.push (Sum.inl AuxK.xTmp) (fun v => v.1.getD false) <|
                        TM2.Stmt.load (fun v => (none, v.2)) <|
                          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.parseTag)
                  (TM2.Stmt.load (fun v => (none, v.2)) <|
                    TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear 0)))
              (TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.revX))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear 0))
  | Sum.inl CtrlΛ.revX =>
    TM2.Stmt.pop (Sum.inl AuxK.xTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xStk) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.revX)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.unpackPad)
  | Sum.inl CtrlΛ.unpackPad =>
    TM2.Stmt.pop (Sum.inl AuxK.io) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.pop (Sum.inl AuxK.io) (fun v _ => v) <|
          TM2.Stmt.pop (Sum.inl AuxK.io) (fun v _ => v) <|
            TM2.Stmt.push (Sum.inl AuxK.padStk) (fun _ => ()) <|
              TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.unpackPad)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.termInit ⟨0, Nat.zero_lt_succ _⟩))
  | Sum.inl (CtrlΛ.termInit k) =>
    C.pushUnits (C.p.coeff k.val) <|
      TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulCheck k ⟨0, Nat.zero_lt_succ _⟩)
  | Sum.inl (CtrlΛ.mulCheck k r) =>
    if r.val < k.val then
      TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulOuter k r)
    else
      TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.termAdd k)
  | Sum.inl (CtrlΛ.mulOuter k r) =>
    TM2.Stmt.pop (Sum.inl AuxK.tStk) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulScan k r))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulMove k r))
  | Sum.inl (CtrlΛ.mulScan k r) =>
    TM2.Stmt.pop (Sum.inl AuxK.xStk) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xTmp) (fun v => v.1.getD false) <|
          TM2.Stmt.pop (Sum.inl AuxK.padStk) (fun v o => (some o.isSome, v.2)) <|
            TM2.Stmt.branch (fun v => v.1 == some true)
              (TM2.Stmt.push (Sum.inl AuxK.tTmp) (fun _ => ()) <|
                TM2.Stmt.load (fun v => (none, v.2)) <|
                  TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulScan k r))
              (TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear 0)))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulRestore k r))
  | Sum.inl (CtrlΛ.mulRestore k r) =>
    TM2.Stmt.pop (Sum.inl AuxK.xTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xStk) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulRestore k r))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulOuter k r))
  | Sum.inl (CtrlΛ.mulMove k r) =>
    TM2.Stmt.pop (Sum.inl AuxK.tTmp) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.push (Sum.inl AuxK.tStk) (fun _ => ()) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulMove k r))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          if h : r.val + 1 < C.d + 1 then
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.mulCheck k ⟨r.val + 1, h⟩)
          else
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.termAdd k))
  | Sum.inl (CtrlΛ.termAdd k) =>
    TM2.Stmt.pop (Sum.inl AuxK.tStk) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.push (Sum.inl AuxK.mStk) (fun _ => ()) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.termAdd k))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          if h : k.val + 1 < C.d + 1 then
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.termInit ⟨k.val + 1, h⟩)
          else
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.enumCheckFuel)
  | Sum.inl CtrlΛ.enumCheckFuel =>
    TM2.Stmt.pop (Sum.inl AuxK.padStk) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadWRev)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear 0))
  | Sum.inl CtrlΛ.loadWRev =>
    TM2.Stmt.pop (Sum.inl AuxK.wStk) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.wTmp) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadWRev)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadWPush)
  | Sum.inl CtrlΛ.loadWPush =>
    TM2.Stmt.pop (Sum.inl AuxK.wTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.wStk) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm false) <|
            TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun v => C.M.inputAlphabet.symm (v.1.getD false)) <|
              TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm true) <|
                TM2.Stmt.load (fun v => (none, v.2)) <|
                  TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadWPush)
        (TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadXRev)
  | Sum.inl CtrlΛ.loadXRev =>
    TM2.Stmt.pop (Sum.inl AuxK.xStk) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xTmp) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadXRev)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadXPush)
  | Sum.inl CtrlΛ.loadXPush =>
    TM2.Stmt.pop (Sum.inl AuxK.xTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xStk) (fun v => v.1.getD false) <|
          TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm false) <|
            TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm true) <|
              TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun v => C.M.inputAlphabet.symm (v.1.getD false)) <|
                TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm true) <|
                  TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm true) <|
                    TM2.Stmt.push (Sum.inr C.M.tm.k₀) (fun _ => C.M.inputAlphabet.symm true) <|
                      TM2.Stmt.load (fun v => (none, v.2)) <|
                        TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.loadXPush)
        (TM2.Stmt.load (fun _ => (none, C.M.tm.initialState)) <|
          TM2.Stmt.goto fun _ => Sum.inr C.M.tm.main)
  | Sum.inl CtrlΛ.afterMR =>
    TM2.Stmt.pop (Sum.inr C.M.tm.k₁) (fun v o => (o.map C.M.outputAlphabet, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear 0))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWCarry)
  | Sum.inl CtrlΛ.nextWCarry =>
    TM2.Stmt.pop (Sum.inl AuxK.wStk) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.branch (fun v => v.1 == some true)
          (TM2.Stmt.push (Sum.inl AuxK.wTmp) (fun _ => false) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
              TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWCarry)
          (TM2.Stmt.push (Sum.inl AuxK.wTmp) (fun _ => true) <|
            TM2.Stmt.load (fun v => (none, v.2)) <|
              TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWRestore))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWOverflow)
  | Sum.inl CtrlΛ.nextWOverflow =>
    TM2.Stmt.pop (Sum.inl AuxK.mStk) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.push (Sum.inl AuxK.wTmp) (fun _ => false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWRestore)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedClearW)
  | Sum.inl CtrlΛ.nextWRestore =>
    TM2.Stmt.pop (Sum.inl AuxK.wTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.wStk) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.nextWRestore)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.enumCheckFuel)
  | Sum.inl CtrlΛ.succeedClearW =>
    TM2.Stmt.pop (Sum.inl AuxK.wTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedClearW)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedClearPad)
  | Sum.inl CtrlΛ.succeedClearPad =>
    TM2.Stmt.pop (Sum.inl AuxK.padStk) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedClearPad)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedRevX)
  | Sum.inl CtrlΛ.succeedRevX =>
    TM2.Stmt.pop (Sum.inl AuxK.xStk) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.xTmp) (fun v => v.1.getD false) <|
          TM2.Stmt.load (fun v => (none, v.2)) <|
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedRevX)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedWrite)
  | Sum.inl CtrlΛ.succeedWrite =>
    TM2.Stmt.pop (Sum.inl AuxK.xTmp) (fun v o => (o, v.2)) <|
      TM2.Stmt.branch (fun v => v.1.isSome)
        (TM2.Stmt.push (Sum.inl AuxK.io) (fun _ => false) <|
          TM2.Stmt.push (Sum.inl AuxK.io) (fun v => v.1.getD false) <|
            TM2.Stmt.push (Sum.inl AuxK.io) (fun _ => true) <|
              TM2.Stmt.load (fun v => (none, v.2)) <|
                TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.succeedWrite)
        (TM2.Stmt.load (fun _ => (none, C.M.tm.initialState)) <| TM2.Stmt.halt)
  | Sum.inl (CtrlΛ.abortClear j) =>
    TM2.Stmt.pop (Sum.inl (finToAuxK j)) (fun v o => (some o.isSome, v.2)) <|
      TM2.Stmt.branch (fun v => v.1 == some true)
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear j))
        (TM2.Stmt.load (fun v => (none, v.2)) <|
          if h : j.val + 1 < 9 then
            TM2.Stmt.goto fun _ => Sum.inl (CtrlΛ.abortClear ⟨j.val + 1, h⟩)
          else
            TM2.Stmt.goto fun _ => Sum.inl CtrlΛ.abortWrite)
  | Sum.inl CtrlΛ.abortWrite =>
    TM2.Stmt.load (fun _ => (none, C.M.tm.initialState)) <|
      C.writeIO (bitEncode C.a).reverse

private def N : FinTM2 :=
  letI : Fintype C.M.tm.K := C.M.tm.kFin
  letI : Fintype C.M.tm.Λ := C.M.tm.ΛFin
  letI : Fintype C.M.tm.σ := C.M.tm.σFin
  { K := C.KN
    k₀ := Sum.inl AuxK.io
    k₁ := Sum.inl AuxK.io
    Γ := C.GN
    Λ := C.ΛN
    main := Sum.inl CtrlΛ.parseTag
    σ := C.σN
    initialState := (none, C.M.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := C.prog }

private def mkStk (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (subS : ∀ k, List (C.M.tm.Γ k)) : ∀ k : C.KN, List (C.GN k)
  | Sum.inl AuxK.io => io
  | Sum.inl AuxK.xStk => xS
  | Sum.inl AuxK.xTmp => xT
  | Sum.inl AuxK.wStk => wS
  | Sum.inl AuxK.wTmp => wT
  | Sum.inl AuxK.padStk => pad
  | Sum.inl AuxK.mStk => m
  | Sum.inl AuxK.tStk => tS
  | Sum.inl AuxK.tTmp => tT
  | Sum.inr k => subS k

private def empSub : ∀ k, List (C.M.tm.Γ k) := fun _ => []

private def cfg (q : CtrlΛ C.d) (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (subS : ∀ k, List (C.M.tm.Γ k) := C.empSub) : C.N.Cfg :=
  ⟨some (Sum.inl q), (none, C.M.tm.initialState), C.mkStk io xS xT wS wT pad m tS tT subS⟩

private lemma initList_N (l : List Bool) :
    initList C.N l = C.cfg CtrlΛ.parseTag l [] [] [] [] [] [] [] [] := by
  simp only [initList, N, cfg]
  congr 1
  funext k
  rcases k with ak | k'
  · cases ak <;> rfl
  · rfl

private lemma haltList_N (l : List Bool) :
    haltList C.N l = ⟨none, (none, C.M.tm.initialState), C.mkStk l [] [] [] [] [] [] [] [] C.empSub⟩ := by
  simp only [haltList, N]
  congr 1
  funext k
  rcases k with ak | k'
  · cases ak <;> rfl
  · rfl

private lemma step_cfg (q : CtrlΛ C.d) (io xS xT wS wT : List Bool) (pad m tS tT : List Unit) (subS) :
    C.N.step (C.cfg q io xS xT wS wT pad m tS tT subS) =
      some (TM2.stepAux (C.prog (Sum.inl q)) (none, C.M.tm.initialState)
        (C.mkStk io xS xT wS wT pad m tS tT subS)) := by
  rfl

/- #### Update helper lemmas for `mkStk` -/

@[local simp] private lemma upd_io {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (io' : List (C.GN (Sum.inl AuxK.io)))
    (pad m tS tT : List Unit) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.io) io' =
      C.mkStk io' xS xT wS wT pad m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_xStk {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (xS' : List (C.GN (Sum.inl AuxK.xStk)))
    (pad m tS tT : List Unit) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.xStk) xS' =
      C.mkStk io xS' xT wS wT pad m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_xTmp {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (xT' : List (C.GN (Sum.inl AuxK.xTmp)))
    (pad m tS tT : List Unit) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.xTmp) xT' =
      C.mkStk io xS xT' wS wT pad m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_wStk {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (wS' : List (C.GN (Sum.inl AuxK.wStk)))
    (pad m tS tT : List Unit) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.wStk) wS' =
      C.mkStk io xS xT wS' wT pad m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_wTmp {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (wT' : List (C.GN (Sum.inl AuxK.wTmp)))
    (pad m tS tT : List Unit) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.wTmp) wT' =
      C.mkStk io xS xT wS wT' pad m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_padStk {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (pad' : List (C.GN (Sum.inl AuxK.padStk))) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.padStk) pad' =
      C.mkStk io xS xT wS wT pad' m tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_mStk {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (m' : List (C.GN (Sum.inl AuxK.mStk))) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.mStk) m' =
      C.mkStk io xS xT wS wT pad m' tS tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_tStk {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (tS' : List (C.GN (Sum.inl AuxK.tStk))) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.tStk) tS' =
      C.mkStk io xS xT wS wT pad m tS' tT subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_tTmp {_ : DecidableEq C.KN} (io xS xT wS wT : List Bool) (pad m tS tT : List Unit)
    (tT' : List (C.GN (Sum.inl AuxK.tTmp))) (subS) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inl AuxK.tTmp) tT' =
      C.mkStk io xS xT wS wT pad m tS tT' subS := by
  funext k; rcases k with ak | k'
  · cases ak <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

@[local simp] private lemma upd_sub {_ : DecidableEq C.KN} {_ : DecidableEq C.M.tm.K}
    (io xS xT wS wT : List Bool) (pad m tS tT : List Unit) (subS)
    (k : C.M.tm.K) (l : List (C.M.tm.Γ k)) :
    Function.update (C.mkStk io xS xT wS wT pad m tS tT subS) (Sum.inr k) l =
      C.mkStk io xS xT wS wT pad m tS tT (Function.update subS k l) := by
  funext k'; rcases k' with ak | k''
  · rw [Function.update_of_ne (by simp)]; cases ak <;> rfl
  · by_cases h : k'' = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update_of_ne (show (Sum.inr k'' : C.KN) ≠ Sum.inr k by simp [h]),
        Function.update_of_ne h, mkStk]

/- #### Subroutine simulation of `C.M.tm` -/

private def liftCfg (xS wS : List Bool) (pad m : List Unit) (c : C.M.tm.Cfg) : C.N.Cfg :=
  ⟨c.l.elim (some (Sum.inl CtrlΛ.afterMR)) (fun l => some (Sum.inr l)),
    (none, c.var), C.mkStk [] xS [] wS [] pad m [] [] c.stk⟩

private lemma stepAux_liftStmt (xS wS : List Bool) (pad m : List Unit)
    (q : TM2.Stmt C.M.tm.Γ C.M.tm.Λ C.M.tm.σ) (v : C.M.tm.σ) (S : ∀ k, List (C.M.tm.Γ k)) :
    TM2.stepAux (C.liftStmt q) (none, v) (C.mkStk [] xS [] wS [] pad m [] [] S) =
      C.liftCfg xS wS pad m (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, C.upd_sub]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, C.upd_sub]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma iterate_lift_to_halt (xS wS : List Bool) (pad m : List Unit)
    (n : ℕ) (c : C.M.tm.Cfg) (v_end : C.M.tm.σ) (S_end : ∀ k, List (C.M.tm.Γ k))
    (h : (flip bind C.M.tm.step)^[n] (some c) = some ⟨none, v_end, S_end⟩) :
    (flip bind C.N.step)^[n] (some (C.liftCfg xS wS pad m c)) =
      some ⟨some (Sum.inl CtrlΛ.afterMR), (none, v_end), C.mkStk [] xS [] wS [] pad m [] [] S_end⟩ := by
  induction n generalizing c with
  | zero =>
    change some c = some ⟨none, v_end, S_end⟩ at h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind C.M.tm.step)^[n] none = _ at h
      rw [iterate_flip_bind_none] at h
      cases h
    · have hstep : C.N.step (C.liftCfg xS wS pad m ⟨some l, v, S⟩) =
          some (C.liftCfg xS wS pad m (TM2.stepAux (C.M.tm.m l) v S)) := by
        change some (TM2.stepAux (C.liftStmt (C.M.tm.m l)) (none, v) _) = _
        exact congrArg some (C.stepAux_liftStmt xS wS pad m (C.M.tm.m l) v S)
      change (flip bind C.N.step)^[n] (C.N.step (C.liftCfg xS wS pad m ⟨some l, v, S⟩)) = _
      rw [hstep]
      exact ih (TM2.stepAux (C.M.tm.m l) v S) h

/- #### Helper lemmas for `pushUnits` and `writeIO` -/

private lemma stepAux_pushUnits {_ : DecidableEq C.KN} (n : ℕ) (st : TM2.Stmt C.GN C.ΛN C.σN) (v : C.σN)
    (io xS xT wS wT : List Bool) (pad m tS tT : List Unit) (subS) :
    TM2.stepAux (C.pushUnits n st) v (C.mkStk io xS xT wS wT pad m tS tT subS) =
      TM2.stepAux st v (C.mkStk io xS xT wS wT pad m (List.replicate n () ++ tS) tT subS) := by
  induction n generalizing tS with
  | zero => rfl
  | succ n ih =>
    simp only [pushUnits, TM2.stepAux, mkStk, C.upd_tStk]
    rw [ih (() :: tS)]
    have hrep : List.replicate n () ++ () :: tS = List.replicate (n + 1) () ++ tS := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]

private lemma stepAux_writeIO {_ : DecidableEq C.KN} (bs io : List Bool) (v : C.σN) :
    TM2.stepAux (C.writeIO bs) v (C.mkStk io [] [] [] [] [] [] [] [] C.empSub) =
      ⟨none, v, C.mkStk (bs.reverse ++ io) [] [] [] [] [] [] [] [] C.empSub⟩ := by
  induction bs generalizing io with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeIO, TM2.stepAux, mkStk, C.upd_io]
    rw [ih (b :: io), List.reverse_cons, List.append_assoc, List.singleton_append]

/- #### Phase 4: Abort and Succeed runs -/

private lemma clearOne_run (j : Fin 9) (io xS xT wS wT : List Bool) (pad m tS tT : List Unit) :
    ∃ n ≤ (C.mkStk io xS xT wS wT pad m tS tT C.empSub (Sum.inl (finToAuxK j))).length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear j) io xS xT wS wT pad m tS tT)) =
        some ⟨some (Sum.inl (if h : j.val + 1 < 9 then CtrlΛ.abortClear ⟨j.val + 1, h⟩ else CtrlΛ.abortWrite)),
          (none, C.M.tm.initialState),
          Function.update (C.mkStk io xS xT wS wT pad m tS tT C.empSub) (Sum.inl (finToAuxK j)) []⟩ := by
  generalize hL : (C.mkStk io xS xT wS wT pad m tS tT C.empSub (Sum.inl (finToAuxK j))) = L
  suffices ∀ (S : ∀ k : C.KN, List (C.GN k)) (L : List (C.GN (Sum.inl (finToAuxK j)))),
      S (Sum.inl (finToAuxK j)) = L →
      ∃ n ≤ L.length + 1,
        (flip bind C.N.step)^[n] (some ⟨some (Sum.inl (CtrlΛ.abortClear j)), (none, C.M.tm.initialState), S⟩) =
          some ⟨some (Sum.inl (if h : j.val + 1 < 9 then CtrlΛ.abortClear ⟨j.val + 1, h⟩ else CtrlΛ.abortWrite)),
            (none, C.M.tm.initialState), Function.update S (Sum.inl (finToAuxK j)) []⟩ by
    exact this _ L hL
  intro S L hSL
  induction L generalizing S with
  | nil =>
    refine rIn_single ?_
    have hupd : Function.update S (Sum.inl (finToAuxK j)) ([] : List (C.GN (Sum.inl (finToAuxK j)))) = S := by
      rw [← hSL]; exact Function.update_eq_self _ _
    simp only [FinTM2.step, TM2.step, N, prog, TM2.stepAux, hSL, List.head?_nil, Option.isSome_none,
      List.tail_nil, beq_iff_eq, reduceCtorEq, Bool.false_eq_true, cond_false, hupd]
    split_ifs <;> rfl
  | cons a rest ih =>
    have hstep : C.N.step ⟨some (Sum.inl (CtrlΛ.abortClear j)), (none, C.M.tm.initialState), S⟩ =
        some ⟨some (Sum.inl (CtrlΛ.abortClear j)), (none, C.M.tm.initialState),
          Function.update S (Sum.inl (finToAuxK j)) rest⟩ := by
      change some (TM2.stepAux (C.prog (Sum.inl (CtrlΛ.abortClear j)))
        (none, C.M.tm.initialState) S) = _
      simp only [prog, TM2.stepAux, hSL, List.head?_cons, Option.isSome_some, List.tail_cons,
        beq_self_eq_true, cond_true]
      congr 2
    have hrest := ih (Function.update S (Sum.inl (finToAuxK j)) rest) (by simp)
    obtain ⟨n_r, hn_r, heq_r⟩ := hrest
    have hrest' : ∃ n ≤ rest.length + 1,
        (flip bind C.N.step)^[n]
          (some ⟨some (Sum.inl (CtrlΛ.abortClear j)), (none, C.M.tm.initialState),
            Function.update S (Sum.inl (finToAuxK j)) rest⟩) =
          some ⟨some (Sum.inl (if h : j.val + 1 < 9 then CtrlΛ.abortClear ⟨j.val + 1, h⟩ else CtrlΛ.abortWrite)),
            (none, C.M.tm.initialState), Function.update S (Sum.inl (finToAuxK j)) []⟩ := by
      refine ⟨n_r, hn_r, heq_r.trans (congrArg some (congrArg (TM2.Cfg.mk _ _) ?_))⟩
      exact Function.update_idem _ _ _
    exact rIn_mono (rIn_trans (rIn_single hstep) hrest') (by simp; omega)

private lemma abort_run (io xS xT wS wT : List Bool) (pad m tS tT : List Unit) :
    ∃ n ≤ io.length + xS.length + xT.length + wS.length + wT.length +
        pad.length + m.length + tS.length + tT.length + 10,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 0) io xS xT wS wT pad m tS tT)) =
        some (haltList C.N (bitEncode C.a)) := by
  have h0 : ∃ n ≤ io.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 0) io xS xT wS wT pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 1) [] xS xT wS wT pad m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 0 io xS xT wS wT pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_io io xS xT wS wT [] pad m tS tT C.empSub)
  have h1 : ∃ n ≤ xS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 1) [] xS xT wS wT pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 2) [] [] xT wS wT pad m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 1 [] xS xT wS wT pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_xStk [] xS xT wS wT [] pad m tS tT C.empSub)
  have h2 : ∃ n ≤ xT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 2) [] [] xT wS wT pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 3) [] [] [] wS wT pad m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 2 [] [] xT wS wT pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_xTmp [] [] xT wS wT [] pad m tS tT C.empSub)
  have h3 : ∃ n ≤ wS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 3) [] [] [] wS wT pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 4) [] [] [] [] wT pad m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 3 [] [] [] wS wT pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_wStk [] [] [] wS wT [] pad m tS tT C.empSub)
  have h4 : ∃ n ≤ wT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 4) [] [] [] [] wT pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 5) [] [] [] [] [] pad m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 4 [] [] [] [] wT pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_wTmp [] [] [] [] wT [] pad m tS tT C.empSub)
  have h5 : ∃ n ≤ pad.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 5) [] [] [] [] [] pad m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 6) [] [] [] [] [] [] m tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 5 [] [] [] [] [] pad m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_padStk [] [] [] [] [] pad m tS tT [] C.empSub)
  have h6 : ∃ n ≤ m.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 6) [] [] [] [] [] [] m tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 7) [] [] [] [] [] [] [] tS tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 6 [] [] [] [] [] [] m tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_mStk [] [] [] [] [] [] m tS tT [] C.empSub)
  have h7 : ∃ n ≤ tS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 7) [] [] [] [] [] [] [] tS tT)) =
        some (C.cfg (CtrlΛ.abortClear 8) [] [] [] [] [] [] [] [] tT) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 7 [] [] [] [] [] [] [] tS tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_tStk [] [] [] [] [] [] [] tS tT [] C.empSub)
  have h8 : ∃ n ≤ tT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.abortClear 8) [] [] [] [] [] [] [] [] tT)) =
        some (C.cfg CtrlΛ.abortWrite [] [] [] [] [] [] [] [] []) := by
    obtain ⟨n, hn, heq⟩ := C.clearOne_run 8 [] [] [] [] [] [] [] [] tT
    refine ⟨n, hn, ?_⟩
    rw [heq]; congr 1
    exact congrArg (TM2.Cfg.mk _ _) (C.upd_tTmp [] [] [] [] [] [] [] [] tT [] C.empSub)
  have hw : C.N.step (C.cfg CtrlΛ.abortWrite [] [] [] [] [] [] [] [] []) =
      some (haltList C.N (bitEncode C.a)) := by
    rw [C.step_cfg]; simp only [prog, TM2.stepAux, cfg, C.stepAux_writeIO,
      List.reverse_reverse, List.append_nil, C.haltList_N]; rfl
  have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans
    (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) (rIn_single hw)
  exact rIn_mono hchain (by omega)

private lemma succeedClearW_run (xS wT : List Bool) (pad : List Unit) :
    ∃ n ≤ wT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.succeedClearW [] xS [] [] wT pad [] [] [])) =
        some (C.cfg CtrlΛ.succeedClearPad [] xS [] [] [] pad [] [] []) := by
  induction wT with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.succeedClearW [] xS [] [] (b :: rest) pad [] [] []) =
        some (C.cfg CtrlΛ.succeedClearW [] xS [] [] rest pad [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp]; rfl
    exact rIn_mono (rIn_trans (rIn_single h1) ih) (by simp; omega)

private lemma succeedClearPad_run (xS : List Bool) (pad : List Unit) :
    ∃ n ≤ pad.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.succeedClearPad [] xS [] [] [] pad [] [] [])) =
        some (C.cfg CtrlΛ.succeedRevX [] xS [] [] [] [] [] [] []) := by
  induction pad with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_padStk]; rfl
  | cons _ rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.succeedClearPad [] xS [] [] [] (() :: rest) [] [] []) =
        some (C.cfg CtrlΛ.succeedClearPad [] xS [] [] [] rest [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_padStk]; rfl
    exact rIn_mono (rIn_trans (rIn_single h1) ih) (by simp; omega)

private lemma succeedRevX_run (xS xT : List Bool) :
    ∃ n ≤ xS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.succeedRevX [] xS xT [] [] [] [] [] [])) =
        some (C.cfg CtrlΛ.succeedWrite [] [] (xS.reverse ++ xT) [] [] [] [] [] []) := by
  induction xS generalizing xT with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.succeedRevX [] (b :: rest) xT [] [] [] [] [] []) =
        some (C.cfg CtrlΛ.succeedRevX [] rest (b :: xT) [] [] [] [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk, C.upd_xTmp]; rfl
    have h2 := ih (b :: xT)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma succeedWrite_run (xs io : List Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.succeedWrite io [] xs [] [] [] [] [] [])) =
        some (haltList C.N (bitEncode xs.reverse ++ io)) := by
  induction xs generalizing io with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp, C.haltList_N, bitEncode_nil_bool]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.succeedWrite io [] (b :: rest) [] [] [] [] [] []) =
        some (C.cfg CtrlΛ.succeedWrite (true :: b :: false :: io) [] rest [] [] [] [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp, C.upd_io]; rfl
    have h2 := ih (true :: b :: false :: io)
    have hbe : bitEncode rest.reverse ++ true :: b :: false :: io =
        bitEncode (b :: rest).reverse ++ io := by
      change bitEncode rest.reverse ++ ([true, b, false] ++ io) = _
      rw [← List.append_assoc, List.reverse_cons]
      congr 1
      clear ih h1 h2
      induction rest.reverse with
      | nil => rfl
      | cons c cs ihc =>
        simp only [List.cons_append, bitEncode_cons_bool, ihc]
    rw [hbe] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma succeed_run (xS wT : List Bool) (pad : List Unit) :
    ∃ n ≤ wT.length + pad.length + 2 * xS.length + 4,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.succeedClearW [] xS [] [] wT pad [] [] [])) =
        some (haltList C.N (bitEncode xS)) := by
  have h1 := C.succeedClearW_run xS wT pad
  have h2 := C.succeedClearPad_run xS pad
  have h3 := C.succeedRevX_run xS []
  rw [List.append_nil] at h3
  have h4 := C.succeedWrite_run xS.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  exact rIn_mono (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) (by omega)

/- #### Phase 1: Parsing `undelimit v` and unpacking `pad` -/

private lemma revX_run (io xS xT : List Bool) :
    ∃ n ≤ xT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.revX io xS xT [] [] [] [] [] [])) =
        some (C.cfg CtrlΛ.unpackPad io (xT.reverse ++ xS) [] [] [] [] [] [] []) := by
  induction xT generalizing xS with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.revX io xS (b :: rest) [] [] [] [] [] []) =
        some (C.cfg CtrlΛ.revX io (b :: xS) rest [] [] [] [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp, C.upd_xStk]; rfl
    have h2 := ih (b :: xS)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma unpackPad_run (pad xS : List Bool) (acc : List Unit) :
    ∃ n ≤ pad.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.unpackPad (bitEncode pad) xS [] [] [] acc [] [] [])) =
        some (C.cfg (CtrlΛ.termInit ⟨0, Nat.zero_lt_succ _⟩) [] xS [] [] []
          (List.replicate pad.length () ++ acc) [] [] []) := by
  induction pad generalizing acc with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io, bitEncode_nil_bool]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.unpackPad (bitEncode (b :: rest)) xS [] [] [] acc [] [] []) =
        some (C.cfg CtrlΛ.unpackPad (bitEncode rest) xS [] [] [] (() :: acc) [] [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io, C.upd_padStk,
        bitEncode_cons_bool]; rfl
    have h2 := ih (() :: acc)
    have hrep : List.replicate rest.length () ++ () :: acc =
        List.replicate (b :: rest).length () ++ acc := by
      simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma parseTag_run (v acc : List Bool) :
    match undelimit v with
    | none =>
      ∃ n ≤ v.length + acc.length + 11,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.parseTag (bitEncode v) [] acc [] [] [] [] [] [])) =
          some (haltList C.N (bitEncode C.a))
    | some (x, pad) =>
      ∃ n ≤ v.length + 1,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.parseTag (bitEncode v) [] acc [] [] [] [] [] [])) =
          some (C.cfg CtrlΛ.revX (bitEncode pad) [] (x.reverse ++ acc) [] [] [] [] [] []) := by
  induction hlen : v.length using Nat.strong_induction_on generalizing v acc with
  | _ m ih =>
    cases v with
    | nil =>
      simp only [undelimit]
      have h1 : C.N.step (C.cfg CtrlΛ.parseTag (bitEncode ([] : List Bool)) [] acc [] [] [] [] [] []) =
          some (C.cfg (CtrlΛ.abortClear 0) [] [] acc [] [] [] [] [] []) := by
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io, bitEncode_nil_bool]; rfl
      have h2 := C.abort_run [] [] acc [] [] [] [] [] []
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
    | cons b₁ rest₁ =>
      cases b₁ with
      | false =>
        simp only [undelimit]
        refine rIn_mono (rIn_single ?_) (by simp)
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io, bitEncode_cons_bool]; rfl
      | true =>
        cases rest₁ with
        | nil =>
          simp only [undelimit]
          have h1 : C.N.step (C.cfg CtrlΛ.parseTag (bitEncode [true]) [] acc [] [] [] [] [] []) =
              some (C.cfg (CtrlΛ.abortClear 0) [] [] acc [] [] [] [] [] []) := by
            rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io,
              bitEncode_cons_bool, bitEncode_nil_bool]; rfl
          have h2 := C.abort_run [] [] acc [] [] [] [] [] []
          exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
        | cons b₂ rest₂ =>
          have h1 : C.N.step (C.cfg CtrlΛ.parseTag (bitEncode (true :: b₂ :: rest₂)) [] acc [] [] [] [] [] []) =
              some (C.cfg CtrlΛ.parseTag (bitEncode rest₂) [] (b₂ :: acc) [] [] [] [] [] []) := by
            rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_io, C.upd_xTmp,
              bitEncode_cons_bool]; rfl
          have hrec := ih rest₂.length (by simp [← hlen]) rest₂ (b₂ :: acc) rfl
          simp only [undelimit]
          cases hu : undelimit rest₂ with
          | none =>
            rw [hu] at hrec
            simp only [Option.map_none]
            refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
            simp only [List.length_cons] at hlen ⊢; omega
          | some xp =>
            rw [hu] at hrec
            rcases xp with ⟨x, pad⟩
            simp only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append]
            refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
            simp only [List.length_cons] at hlen; omega

private lemma undelimit_lengths {v x pad : List Bool} (h : undelimit v = some (x, pad)) :
    2 * x.length + 1 + pad.length = v.length := by
  induction hlen : v.length using Nat.strong_induction_on generalizing v x pad with
  | _ m ih =>
    cases v with
    | nil => simp [undelimit] at h
    | cons b₁ rest₁ =>
      cases b₁ with
      | false =>
        simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [List.length_nil, List.length_cons] at hlen ⊢; omega
      | true =>
        cases rest₁ with
        | nil => simp [undelimit] at h
        | cons b₂ rest₂ =>
          simp only [undelimit, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨x', pad'⟩, hu, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          have hrec := ih rest₂.length (by simp [← hlen]) hu rfl
          simp only [List.length_cons] at *
          omega

/- #### Phase 2: Fuel-clocked exact evaluation of `p.eval x.length` -/

private lemma mulRestore_run (k r : Fin (C.d + 1)) (xS xT : List Bool) (pad m tS tT : List Unit) :
    ∃ n ≤ xT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulRestore k r) [] xS xT [] [] pad m tS tT)) =
        some (C.cfg (CtrlΛ.mulOuter k r) [] (xT.reverse ++ xS) [] [] [] pad m tS tT) := by
  induction xT generalizing xS with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg (CtrlΛ.mulRestore k r) [] xS (b :: rest) [] [] pad m tS tT) =
        some (C.cfg (CtrlΛ.mulRestore k r) [] (b :: xS) rest [] [] pad m tS tT) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp, C.upd_xStk]; rfl
    have h2 := ih (b :: xS)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma mulScan_run (k r : Fin (C.d + 1)) (xS xT : List Bool) (pad m tS tT : List Unit) :
    if xS.length ≤ pad.length then
      ∃ n ≤ xS.length + 1,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulScan k r) [] xS xT [] [] pad m tS tT)) =
          some (C.cfg (CtrlΛ.mulRestore k r) [] [] (xS.reverse ++ xT) [] []
            (pad.drop xS.length) m tS (List.replicate xS.length () ++ tT))
    else
      ∃ n ≤ 2 * pad.length + xS.length + xT.length + m.length + tS.length + tT.length + 12,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulScan k r) [] xS xT [] [] pad m tS tT)) =
          some (haltList C.N (bitEncode C.a)) := by
  induction xS generalizing xT pad tT with
  | nil =>
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil, List.nil_append,
      List.drop_zero, List.replicate_zero]
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk]; rfl
  | cons b rest ih =>
    cases pad with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.not_le, Nat.zero_lt_succ, ↓reduceIte]
      have h1 : C.N.step (C.cfg (CtrlΛ.mulScan k r) [] (b :: rest) xT [] [] [] m tS tT) =
          some (C.cfg (CtrlΛ.abortClear 0) [] rest (b :: xT) [] [] [] m tS tT) := by
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk, C.upd_xTmp, C.upd_padStk]; rfl
      have h2 := C.abort_run [] rest (b :: xT) [] [] [] m tS tT
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
    | cons u pad' =>
      have h1 : C.N.step (C.cfg (CtrlΛ.mulScan k r) [] (b :: rest) xT [] [] (u :: pad') m tS tT) =
          some (C.cfg (CtrlΛ.mulScan k r) [] rest (b :: xT) [] [] pad' m tS (() :: tT)) := by
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk, C.upd_xTmp,
          C.upd_padStk, C.upd_tTmp]; rfl
      have hrec := ih (b :: xT) pad' (() :: tT)
      by_cases hle : rest.length ≤ pad'.length
      · have hle' : (b :: rest).length ≤ (u :: pad').length := by simp; omega
        rw [if_pos hle] at hrec
        rw [if_pos hle']
        have hrep : List.replicate rest.length () ++ () :: tT =
            List.replicate (b :: rest).length () ++ tT := by
          simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrec
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
          List.drop_succ_cons]
        refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
        omega
      · have hle' : ¬ (b :: rest).length ≤ (u :: pad').length := by
          simp only [List.length_cons]; omega
        rw [if_neg hle] at hrec
        rw [if_neg hle']
        refine rIn_mono (rIn_trans (rIn_single h1) hrec) ?_
        simp only [List.length_cons]; omega

private lemma mulMove_run (k r : Fin (C.d + 1)) (xS : List Bool) (pad m tS tT : List Unit) :
    ∃ n ≤ tT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulMove k r) [] xS [] [] [] pad m tS tT)) =
        some (C.cfg (if h : r.val + 1 < C.d + 1 then CtrlΛ.mulCheck k ⟨r.val + 1, h⟩ else CtrlΛ.termAdd k)
          [] xS [] [] [] pad m (List.replicate tT.length () ++ tS) []) := by
  induction tT generalizing tS with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp only [prog, TM2.stepAux, cfg, mkStk, List.head?_nil,
      Option.isSome_none, List.tail_nil, C.upd_tTmp, beq_iff_eq, reduceCtorEq, Bool.false_eq_true,
      cond_false, List.length_nil, List.replicate_zero, List.nil_append]
    split_ifs <;> rfl
  | cons _ rest ih =>
    have h1 : C.N.step (C.cfg (CtrlΛ.mulMove k r) [] xS [] [] [] pad m tS (() :: rest)) =
        some (C.cfg (CtrlΛ.mulMove k r) [] xS [] [] [] pad m (() :: tS) rest) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_tTmp, C.upd_tStk]; rfl
    have h2 := ih (() :: tS)
    have hrep : List.replicate rest.length () ++ () :: tS =
        List.replicate (() :: rest).length () ++ tS := by
      simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma mulOuter_run (k r : Fin (C.d + 1)) (xS : List Bool) (pad m tS tT : List Unit) :
    if tS.length * xS.length ≤ pad.length then
      ∃ n ≤ tS.length * (2 * xS.length + 3) + 1,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulOuter k r) [] xS [] [] [] pad m tS tT)) =
          some (C.cfg (CtrlΛ.mulMove k r) [] xS [] [] []
            (pad.drop (tS.length * xS.length)) m [] (List.replicate (tS.length * xS.length) () ++ tT))
    else
      ∃ n ≤ (pad.length + 1) * (2 * xS.length + 3) + 2 * pad.length + xS.length + m.length +
          tS.length + tT.length + 15,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulOuter k r) [] xS [] [] [] pad m tS tT)) =
          some (haltList C.N (bitEncode C.a)) := by
  induction tS generalizing pad tT with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_le, ↓reduceIte, List.drop_zero,
      List.replicate_zero, List.nil_append]
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_tStk]; rfl
  | cons _ rest ih =>
    have h1 : C.N.step (C.cfg (CtrlΛ.mulOuter k r) [] xS [] [] [] pad m (() :: rest) tT) =
        some (C.cfg (CtrlΛ.mulScan k r) [] xS [] [] [] pad m rest tT) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_tStk]; rfl
    have hscan := C.mulScan_run k r xS [] pad m rest tT
    by_cases hxle : xS.length ≤ pad.length
    · rw [if_pos hxle] at hscan
      rw [List.append_nil] at hscan
      have hrest := C.mulRestore_run k r [] xS.reverse (pad.drop xS.length) m rest
        (List.replicate xS.length () ++ tT)
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hrest
      have hrec := ih (pad.drop xS.length) (List.replicate xS.length () ++ tT)
      have hmul : ((() :: rest).length) * xS.length = xS.length + rest.length * xS.length := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      have hdrop_len : (pad.drop xS.length).length = pad.length - xS.length := List.length_drop
      by_cases htot : ((() :: rest).length) * xS.length ≤ pad.length
      · have htot' : rest.length * xS.length ≤ (pad.drop xS.length).length := by omega
        rw [if_pos htot]
        rw [if_pos htot'] at hrec
        have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_single h1) hscan) hrest) hrec
        rw [List.drop_drop, ← hmul] at hchain
        rw [← List.append_assoc, ← List.replicate_add,
          Nat.add_comm (rest.length * xS.length) xS.length, ← hmul] at hchain
        exact rIn_mono hchain (by simp only [List.length_cons, Nat.succ_mul]; omega)
      · have htot' : ¬ rest.length * xS.length ≤ (pad.drop xS.length).length := by omega
        rw [if_neg htot]
        rw [if_neg htot'] at hrec
        have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_single h1) hscan) hrest) hrec
        have hxpos : 1 ≤ xS.length := by
          by_contra h0; have : xS.length = 0 := by omega
          rw [this, Nat.mul_zero] at htot; exact htot (Nat.zero_le _)
        have hpad_dec : (pad.drop xS.length).length + 1 ≤ pad.length := by omega
        have hbound : 1 + (xS.length + 1) + (xS.length + 1) +
            (((pad.drop xS.length).length + 1) * (2 * xS.length + 3) +
              2 * (pad.drop xS.length).length + xS.length + m.length + rest.length +
              (List.replicate xS.length () ++ tT).length + 15) ≤
            (pad.length + 1) * (2 * xS.length + 3) + 2 * pad.length + xS.length + m.length +
              (() :: rest).length + tT.length + 15 := by
          simp only [List.length_append, List.length_replicate, List.length_cons]
          have hmul_le : ((pad.drop xS.length).length + 1) * (2 * xS.length + 3) +
              (2 * xS.length + 3) ≤ (pad.length + 1) * (2 * xS.length + 3) := by
            have : ((pad.drop xS.length).length + 1) + 1 ≤ pad.length + 1 := by omega
            calc ((pad.drop xS.length).length + 1) * (2 * xS.length + 3) + (2 * xS.length + 3)
              _ = (((pad.drop xS.length).length + 1) + 1) * (2 * xS.length + 3) := by ring
              _ ≤ (pad.length + 1) * (2 * xS.length + 3) := Nat.mul_le_mul_right _ this
          omega
        exact rIn_mono hchain hbound
    · rw [if_neg hxle] at hscan
      have htot : ¬ ((() :: rest).length) * xS.length ≤ pad.length := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      rw [if_neg htot]
      exact rIn_mono (rIn_trans (rIn_single h1) hscan) (by simp only [List.length_nil, List.length_cons]; omega)

private lemma termAdd_run (k : Fin (C.d + 1)) (xS : List Bool) (pad m tS : List Unit) :
    ∃ n ≤ tS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.termAdd k) [] xS [] [] [] pad m tS [])) =
        some (C.cfg (if h : k.val + 1 < C.d + 1 then CtrlΛ.termInit ⟨k.val + 1, h⟩ else CtrlΛ.enumCheckFuel)
          [] xS [] [] [] pad (List.replicate tS.length () ++ m) [] []) := by
  induction tS generalizing m with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp only [prog, TM2.stepAux, cfg, mkStk, List.head?_nil,
      Option.isSome_none, List.tail_nil, C.upd_tStk, beq_iff_eq, reduceCtorEq, Bool.false_eq_true,
      cond_false, List.length_nil, List.replicate_zero, List.nil_append]
    split_ifs <;> rfl
  | cons _ rest ih =>
    have h1 : C.N.step (C.cfg (CtrlΛ.termAdd k) [] xS [] [] [] pad m (() :: rest) []) =
        some (C.cfg (CtrlΛ.termAdd k) [] xS [] [] [] pad (() :: m) rest []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_tStk, C.upd_mStk]; rfl
    have h2 := ih (() :: m)
    have hrep : List.replicate rest.length () ++ () :: m =
        List.replicate (() :: rest).length () ++ m := by
      simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private def roundFuel (c n r k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico r k, c * n ^ (j + 1)

private lemma mulRounds_run (k : Fin (C.d + 1)) (r : Fin (C.d + 1)) (hr : r.val ≤ k.val)
    (xS : List Bool) (pad m tS : List Unit) (B : ℕ) (hB : pad.length + tS.length ≤ B)
    (htS : tS.length = C.p.coeff k.val * xS.length ^ r.val) :
    let rf := roundFuel (C.p.coeff k.val) xS.length r.val k.val
    if rf ≤ pad.length then
      ∃ n ≤ (k.val - r.val) * ((B + 1) * (2 * xS.length + 5) + 5) + 1,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulCheck k r) [] xS [] [] [] pad m tS [])) =
          some (C.cfg (CtrlΛ.termAdd k) [] xS [] [] []
            (pad.drop rf) m (List.replicate (C.p.coeff k.val * xS.length ^ k.val) ()) [])
    else
      ∃ n ≤ (k.val - r.val + 1) * ((B + 1) * (2 * xS.length + 5) + 5) +
          3 * B + xS.length + m.length + 20,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.mulCheck k r) [] xS [] [] [] pad m tS [])) =
          some (haltList C.N (bitEncode C.a)) := by
  dsimp only
  induction hrem : k.val - r.val generalizing r pad tS with
  | zero =>
    have hrk : r.val = k.val := by omega
    have hrf : roundFuel (C.p.coeff k.val) xS.length r.val k.val = 0 := by
      simp [roundFuel, hrk]
    rw [hrf, if_pos (Nat.zero_le _), List.drop_zero]
    have htS_eq : tS = List.replicate (C.p.coeff k.val * xS.length ^ k.val) () := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by rw [htS, hrk], fun u _ => rfl⟩
    rw [htS_eq]
    refine rIn_mono (rIn_single ?_) (by omega)
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, hrk]; rfl
  | succ rem ih =>
    have hrlt : r.val < k.val := by omega
    have hr1 : r.val + 1 < C.d + 1 := by omega
    have h1 : C.N.step (C.cfg (CtrlΛ.mulCheck k r) [] xS [] [] [] pad m tS []) =
        some (C.cfg (CtrlΛ.mulOuter k r) [] xS [] [] [] pad m tS []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, hrlt]; rfl
    have hrf_split : roundFuel (C.p.coeff k.val) xS.length r.val k.val =
        tS.length * xS.length + roundFuel (C.p.coeff k.val) xS.length (r.val + 1) k.val := by
      simp only [roundFuel]
      rw [Finset.sum_eq_sum_Ico_succ_bot hrlt, htS, mul_assoc, ← pow_succ]
    have houter := C.mulOuter_run k r xS pad m tS []
    by_cases hstep_le : tS.length * xS.length ≤ pad.length
    · rw [if_pos hstep_le] at houter
      rw [List.append_nil] at houter
      have hmove := C.mulMove_run k r xS (pad.drop (tS.length * xS.length)) m []
        (List.replicate (tS.length * xS.length) ())
      simp only [hr1, ↓reduceDIte, List.length_replicate, List.append_nil] at hmove
      have hnext_len : (List.replicate (tS.length * xS.length) ()).length =
          C.p.coeff k.val * xS.length ^ (r.val + 1) := by
        rw [List.length_replicate, htS, mul_assoc, ← pow_succ]
      have hdrop_len : (pad.drop (tS.length * xS.length)).length = pad.length - tS.length * xS.length :=
        List.length_drop
      have hB' : (pad.drop (tS.length * xS.length)).length +
          (List.replicate (tS.length * xS.length) ()).length ≤ B := by
        rw [hdrop_len, List.length_replicate]; omega
      have hrec := ih ⟨r.val + 1, hr1⟩ (show r.val + 1 ≤ k.val by omega)
        (pad.drop (tS.length * xS.length))
        (List.replicate (tS.length * xS.length) ()) hB' hnext_len (show k.val - (r.val + 1) = rem by omega)
      have hchain_pre := rIn_trans (rIn_trans (rIn_single h1) houter) hmove
      have hpre_le : 1 + (tS.length * (2 * xS.length + 3) + 1) + (tS.length * xS.length + 1) ≤
          (B + 1) * (2 * xS.length + 5) + 5 := by
        have hle1 : tS.length * (2 * xS.length + 3) ≤ (B + 1) * (2 * xS.length + 3) :=
          Nat.mul_le_mul_right _ (by omega)
        have hle2 : tS.length * xS.length ≤ (B + 1) * 1 := by omega
        nlinarith
      by_cases htot : roundFuel (C.p.coeff k.val) xS.length r.val k.val ≤ pad.length
      · have htot' : roundFuel (C.p.coeff k.val) xS.length (r.val + 1) k.val ≤
            (pad.drop (tS.length * xS.length)).length := by omega
        rw [if_pos htot]
        rw [if_pos htot'] at hrec
        have hfull := rIn_trans hchain_pre hrec
        rw [List.drop_drop, ← hrf_split] at hfull
        exact rIn_mono hfull (by
          have : (rem + 1) * ((B + 1) * (2 * xS.length + 5) + 5) =
              ((B + 1) * (2 * xS.length + 5) + 5) + rem * ((B + 1) * (2 * xS.length + 5) + 5) := by ring
          omega)
      · have htot' : ¬ roundFuel (C.p.coeff k.val) xS.length (r.val + 1) k.val ≤
            (pad.drop (tS.length * xS.length)).length := by omega
        rw [if_neg htot]
        rw [if_neg htot'] at hrec
        have hfull := rIn_trans hchain_pre hrec
        exact rIn_mono hfull (by
          have : (rem + 1 + 1) * ((B + 1) * (2 * xS.length + 5) + 5) =
              ((B + 1) * (2 * xS.length + 5) + 5) + (rem + 1) * ((B + 1) * (2 * xS.length + 5) + 5) := by ring
          omega)
    · rw [if_neg hstep_le] at houter
      have htot : ¬ roundFuel (C.p.coeff k.val) xS.length r.val k.val ≤ pad.length := by omega
      rw [if_neg htot]
      have hfull := rIn_trans (rIn_single h1) houter
      have hle_b : (pad.length + 1) * (2 * xS.length + 3) ≤ (B + 1) * (2 * xS.length + 5) := by
        calc (pad.length + 1) * (2 * xS.length + 3)
          _ ≤ (B + 1) * (2 * xS.length + 3) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (B + 1) * (2 * xS.length + 5) := Nat.mul_le_mul_left _ (by omega)
      have hle_rem : (B + 1) * (2 * xS.length + 5) + 5 ≤
          (rem + 1 + 1) * ((B + 1) * (2 * xS.length + 5) + 5) :=
        Nat.le_mul_of_pos_left _ (by omega)
      simp only [List.length_nil] at hfull
      exact rIn_mono hfull (by omega)

private def tailFuel (p : Polynomial ℕ) (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico k (p.natDegree + 1), ∑ r ∈ Finset.range j, p.coeff j * n ^ (r + 1)

private def tailEval (p : Polynomial ℕ) (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico k (p.natDegree + 1), p.coeff j * n ^ j

private lemma polyPhase_run (k : Fin (C.d + 1)) (xS : List Bool) (pad m : List Unit)
    (B₀ : ℕ) (hB₀ : pad.length + m.length + tailEval C.p 1 k.val ≤ B₀) :
    let tf := tailFuel C.p xS.length k.val
    let te := tailEval C.p xS.length k.val
    if tf ≤ pad.length then
      ∃ n ≤ (C.d + 1 - k.val) * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5),
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.termInit k) [] xS [] [] [] pad m [] [])) =
          some (C.cfg CtrlΛ.enumCheckFuel [] xS [] [] []
            (pad.drop tf) (List.replicate te () ++ m) [] [])
    else
      ∃ n ≤ (C.d + 1 - k.val) * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) +
          4 * B₀ + xS.length + 25,
        (flip bind C.N.step)^[n] (some (C.cfg (CtrlΛ.termInit k) [] xS [] [] [] pad m [] [])) =
          some (haltList C.N (bitEncode C.a)) := by
  dsimp only
  induction hrem : C.d + 1 - k.val generalizing k pad m with
  | zero => omega
  | succ rem ih =>
    have hte1_split : tailEval C.p 1 k.val = C.p.coeff k.val + tailEval C.p 1 (k.val + 1) := by
      simp only [tailEval]
      rw [Finset.sum_eq_sum_Ico_succ_bot k.isLt, one_pow, mul_one]
    have hinit : C.N.step (C.cfg (CtrlΛ.termInit k) [] xS [] [] [] pad m [] []) =
        some (C.cfg (CtrlΛ.mulCheck k ⟨0, Nat.zero_lt_succ _⟩) [] xS [] [] []
          pad m (List.replicate (C.p.coeff k.val) ()) []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, C.stepAux_pushUnits]; rfl
    have hB_k : pad.length + (List.replicate (C.p.coeff k.val) ()).length ≤ B₀ := by
      rw [List.length_replicate]; omega
    have hmr := C.mulRounds_run k ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le _) xS pad m
      (List.replicate (C.p.coeff k.val) ()) B₀ hB_k (by simp)
    have hrf_eq : roundFuel (C.p.coeff k.val) xS.length 0 k.val =
        ∑ r ∈ Finset.range k.val, C.p.coeff k.val * xS.length ^ (r + 1) := by
      simp [roundFuel, Nat.Ico_zero_eq_range]
    have htf_split : tailFuel C.p xS.length k.val =
        roundFuel (C.p.coeff k.val) xS.length 0 k.val + tailFuel C.p xS.length (k.val + 1) := by
      simp only [tailFuel, hrf_eq]
      rw [Finset.sum_eq_sum_Ico_succ_bot k.isLt]
    have hte_split : tailEval C.p xS.length k.val =
        C.p.coeff k.val * xS.length ^ k.val + tailEval C.p xS.length (k.val + 1) := by
      simp only [tailEval]
      rw [Finset.sum_eq_sum_Ico_succ_bot k.isLt]
    by_cases hrf_le : roundFuel (C.p.coeff k.val) xS.length 0 k.val ≤ pad.length
    · rw [if_pos hrf_le] at hmr
      have hterm_le : C.p.coeff k.val * xS.length ^ k.val ≤
          roundFuel (C.p.coeff k.val) xS.length 0 k.val + C.p.coeff k.val := by
        rw [hrf_eq]
        cases hk0 : k.val with
        | zero => simp
        | succ k' =>
          have hmem : k' ∈ Finset.range (k' + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
          have hle := Finset.single_le_sum (f := fun r => C.p.coeff (k' + 1) * xS.length ^ (r + 1))
            (fun _ _ => Nat.zero_le _) hmem
          omega
      have hadd := C.termAdd_run k xS (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val)) m
        (List.replicate (C.p.coeff k.val * xS.length ^ k.val) ())
      rw [List.length_replicate] at hadd
      have hstep_cost : 1 + ((k.val - 0) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + 1) +
          (C.p.coeff k.val * xS.length ^ k.val + 1) ≤
          (C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5 := by
        have hk_le : k.val ≤ C.d + 2 := by have := k.isLt; omega
        have hmul_k : k.val * ((B₀ + 1) * (2 * xS.length + 5) + 5) ≤
            (C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) := Nat.mul_le_mul_right _ hk_le
        have hcoef_le_B : C.p.coeff k.val * xS.length ^ k.val ≤ B₀ := by
          rw [List.length_replicate] at hB_k; omega
        simp only [Nat.sub_zero]
        omega
      have hchain_k := rIn_trans (rIn_trans (rIn_single hinit) hmr) hadd
      by_cases hk1 : k.val + 1 < C.d + 1
      · simp only [hk1, ↓reduceDIte] at hchain_k
        have hdrop_len : (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val)).length =
            pad.length - roundFuel (C.p.coeff k.val) xS.length 0 k.val := List.length_drop
        have hB' : (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val)).length +
            (List.replicate (C.p.coeff k.val * xS.length ^ k.val) () ++ m).length +
            tailEval C.p 1 (k.val + 1) ≤ B₀ := by
          rw [hdrop_len, List.length_append, List.length_replicate]
          omega
        have hrec := ih ⟨k.val + 1, hk1⟩ (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val))
          (List.replicate (C.p.coeff k.val * xS.length ^ k.val) () ++ m) hB'
          (show C.d + 1 - (k.val + 1) = rem by omega)
        by_cases htot : tailFuel C.p xS.length k.val ≤ pad.length
        · have htot' : tailFuel C.p xS.length (k.val + 1) ≤
              (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val)).length := by omega
          rw [if_pos htot]
          rw [if_pos htot'] at hrec
          have hfull := rIn_trans hchain_k hrec
          rw [List.drop_drop, ← htf_split] at hfull
          rw [← List.append_assoc, ← List.replicate_add,
            Nat.add_comm _ (C.p.coeff k.val * xS.length ^ k.val), ← hte_split] at hfull
          exact rIn_mono hfull (by
            have : (rem + 1) * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) =
                ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) +
                rem * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) := by ring
            omega)
        · have htot' : ¬ tailFuel C.p xS.length (k.val + 1) ≤
              (pad.drop (roundFuel (C.p.coeff k.val) xS.length 0 k.val)).length := by omega
          rw [if_neg htot]
          rw [if_neg htot'] at hrec
          have hfull := rIn_trans hchain_k hrec
          exact rIn_mono hfull (by
            have : (rem + 1) * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) =
                ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) +
                rem * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) := by ring
            omega)
      · simp only [hk1, ↓reduceDIte] at hchain_k
        have htf_end : tailFuel C.p xS.length (k.val + 1) = 0 := by
          simp [tailFuel, Finset.Ico_eq_empty_of_le (show C.p.natDegree + 1 ≤ k.val + 1 by dsimp [d] at hk1; omega)]
        have hte_end : tailEval C.p xS.length (k.val + 1) = 0 := by
          simp [tailEval, Finset.Ico_eq_empty_of_le (show C.p.natDegree + 1 ≤ k.val + 1 by dsimp [d] at hk1; omega)]
        have htf_eq : tailFuel C.p xS.length k.val = roundFuel (C.p.coeff k.val) xS.length 0 k.val := by omega
        have hte_eq : tailEval C.p xS.length k.val = C.p.coeff k.val * xS.length ^ k.val := by omega
        rw [htf_eq, hte_eq, if_pos hrf_le]
        have hrem0 : rem = 0 := by omega
        subst hrem0
        exact rIn_mono hchain_k (by omega)
    · rw [if_neg hrf_le] at hmr
      have htot : ¬ tailFuel C.p xS.length k.val ≤ pad.length := by omega
      rw [if_neg htot]
      have hfull := rIn_trans (rIn_single hinit) hmr
      have hk_le : k.val - 0 + 1 ≤ C.d + 2 := by have := k.isLt; omega
      have hmul_k : (k.val - 0 + 1) * ((B₀ + 1) * (2 * xS.length + 5) + 5) ≤
          (C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) := Nat.mul_le_mul_right _ hk_le
      have hrem_le : (C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5 ≤
          (rem + 1) * ((C.d + 2) * ((B₀ + 1) * (2 * xS.length + 5) + 5) + B₀ + 5) :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine rIn_mono hfull ?_
      dsimp only [Fin.val_zero]
      omega

/- #### Phase 3: Loading `(x, w)`, running `C.M`, advancing `nextWord`, and witness loop -/

private lemma loadWRev_run (xS wS wT : List Bool) (pad m : List Unit) :
    ∃ n ≤ wS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.loadWRev [] xS [] wS wT pad m [] [])) =
        some (C.cfg CtrlΛ.loadWPush [] xS [] [] (wS.reverse ++ wT) pad m [] []) := by
  induction wS generalizing wT with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wStk]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.loadWRev [] xS [] (b :: rest) wT pad m [] []) =
        some (C.cfg CtrlΛ.loadWRev [] xS [] rest (b :: wT) pad m [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wStk, C.upd_wTmp]; rfl
    have h2 := ih (b :: wT)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma loadWPush_run (xS wS wT : List Bool) (pad m : List Unit) (acc : List Bool) :
    ∃ n ≤ wT.length + 1,
      (flip bind C.N.step)^[n]
        (some (C.cfg CtrlΛ.loadWPush [] xS [] wS wT pad m [] []
          (Function.update C.empSub C.M.tm.k₀ (acc.map C.M.inputAlphabet.symm)))) =
        some (C.cfg CtrlΛ.loadXRev [] xS [] (wT.reverse ++ wS) [] pad m [] []
          (Function.update C.empSub C.M.tm.k₀
            ((false :: (bitEncode wT.reverse ++ acc)).map C.M.inputAlphabet.symm))) := by
  induction wT generalizing wS acc with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp, C.upd_sub,
      bitEncode_nil_bool]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.loadWPush [] xS [] wS (b :: rest) pad m [] []
          (Function.update C.empSub C.M.tm.k₀ (acc.map C.M.inputAlphabet.symm))) =
        some (C.cfg CtrlΛ.loadWPush [] xS [] (b :: wS) rest pad m [] []
          (Function.update C.empSub C.M.tm.k₀
            ((true :: b :: false :: acc).map C.M.inputAlphabet.symm))) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp, C.upd_wStk,
        C.upd_sub]; rfl
    have h2 := ih (b :: wS) (true :: b :: false :: acc)
    have hbe : bitEncode rest.reverse ++ true :: b :: false :: acc =
        bitEncode (b :: rest).reverse ++ acc := by
      change bitEncode rest.reverse ++ ([true, b, false] ++ acc) = _
      rw [← List.append_assoc, List.reverse_cons]
      congr 1
      clear ih h1 h2
      induction rest.reverse with
      | nil => rfl
      | cons c cs ihc => simp only [List.cons_append, bitEncode_cons_bool, ihc]
    rw [hbe] at h2
    rw [show (b :: rest).reverse ++ wS = rest.reverse ++ b :: wS by simp]
    refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
    simp only [List.length_cons]; omega

private lemma loadXRev_run (xS xT wS : List Bool) (pad m : List Unit) (subS) :
    ∃ n ≤ xS.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.loadXRev [] xS xT wS [] pad m [] [] subS)) =
        some (C.cfg CtrlΛ.loadXPush [] [] (xS.reverse ++ xT) wS [] pad m [] [] subS) := by
  induction xS generalizing xT with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.loadXRev [] (b :: rest) xT wS [] pad m [] [] subS) =
        some (C.cfg CtrlΛ.loadXRev [] rest (b :: xT) wS [] pad m [] [] subS) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xStk, C.upd_xTmp]; rfl
    have h2 := ih (b :: xT)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private def delimitBody : List Bool → List Bool
  | [] => []
  | b :: l => true :: true :: true :: b :: true :: false :: delimitBody l

private lemma delimitBody_append_false (l rest : List Bool) :
    delimitBody l ++ (false :: rest) = delimit (bitEncode l) ++ rest := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [delimitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma loadXPush_run (xS xT wS : List Bool) (pad m : List Unit) (acc : List Bool) :
    ∃ n ≤ xT.length + 1,
      (flip bind C.N.step)^[n]
        (some (C.cfg CtrlΛ.loadXPush [] xS xT wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₀ (acc.map C.M.inputAlphabet.symm)))) =
        some (C.liftCfg (xT.reverse ++ xS) wS pad m
          (initList C.M.tm ((delimitBody xT.reverse ++ acc).map C.M.inputAlphabet.symm))) := by
  induction xT generalizing xS acc with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp only [prog, TM2.stepAux, cfg, mkStk, List.head?_nil,
      Option.isSome_none, List.tail_nil, C.upd_xTmp, Bool.false_eq_true, cond_false,
      List.reverse_nil, List.nil_append, delimitBody, liftCfg]
    congr 2
    funext k; rcases k with ak | k'
    · cases ak <;> rfl
    · simp only [mkStk, initList]
      by_cases hk : k' = C.M.tm.k₀
      · subst hk; simp
      · simp [Function.update_of_ne hk, hk, empSub]
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.loadXPush [] xS (b :: rest) wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₀ (acc.map C.M.inputAlphabet.symm))) =
        some (C.cfg CtrlΛ.loadXPush [] (b :: xS) rest wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₀
            ((true :: true :: true :: b :: true :: false :: acc).map C.M.inputAlphabet.symm))) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_xTmp, C.upd_xStk,
        C.upd_sub]; rfl
    have h2 := ih (b :: xS) (true :: true :: true :: b :: true :: false :: acc)
    have hdb : delimitBody rest.reverse ++ true :: true :: true :: b :: true :: false :: acc =
        delimitBody (b :: rest).reverse ++ acc := by
      change delimitBody rest.reverse ++ ([true, true, true, b, true, false] ++ acc) = _
      rw [← List.append_assoc, List.reverse_cons]
      congr 1
      clear ih h1 h2
      induction rest.reverse with
      | nil => rfl
      | cons c cs ihc => simp only [List.cons_append, delimitBody, ihc]
    rw [hdb] at h2
    rw [show (b :: rest).reverse ++ xS = rest.reverse ++ b :: xS by simp]
    refine rIn_mono (rIn_trans (rIn_single h1) h2) ?_
    simp only [List.length_cons]; omega

private lemma callMR_run (xS wS : List Bool) (pad m : List Unit) :
    ∃ n ≤ 2 * wS.length + 2 * xS.length + 5 + C.M.time.eval (6 * xS.length + 3 * wS.length + 1),
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.loadWRev [] xS [] wS [] pad m [] [])) =
        some (C.cfg (if C.R (xS, wS) then CtrlΛ.abortClear 0 else CtrlΛ.nextWCarry)
          [] xS [] wS [] pad m [] []) := by
  have h1 := C.loadWRev_run xS wS [] pad m
  rw [List.append_nil] at h1
  have h2 := C.loadWPush_run xS [] wS.reverse pad m []
  rw [List.reverse_reverse, List.append_nil, List.append_nil, List.length_reverse] at h2
  have hEmp : Function.update C.empSub C.M.tm.k₀ (([] : List Bool).map C.M.inputAlphabet.symm) = C.empSub := by
    funext k; by_cases hk : k = C.M.tm.k₀
    · subst hk; simp [empSub]
    · simp [Function.update_of_ne hk]
  rw [hEmp] at h2
  have h3 := C.loadXRev_run xS [] wS pad m
    (Function.update C.empSub C.M.tm.k₀ ((false :: bitEncode wS).map C.M.inputAlphabet.symm))
  rw [List.append_nil] at h3
  have h4 := C.loadXPush_run [] xS.reverse wS pad m (false :: bitEncode wS)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, delimitBody_append_false,
    ← bitEncode_pair_bool] at h4
  obtain ⟨⟨nR, hnR⟩, htimeR⟩ := C.M.outputsFun (xS, wS)
  have h5 : (flip bind C.N.step)^[nR]
      (some (C.liftCfg xS wS pad m (initList C.M.tm ((bitEncode (xS, wS)).map C.M.inputAlphabet.symm)))) =
      some ⟨some (Sum.inl CtrlΛ.afterMR), (none, C.M.tm.initialState),
        C.mkStk [] xS [] wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₁ [C.M.outputAlphabet.symm (C.R (xS, wS))])⟩ := by
    have hl := C.iterate_lift_to_halt xS wS pad m nR _ _ _ hnR
    convert hl using 2
    · rfl
    · congr 1
      congr 1
      funext k
      rcases k with ak | k'
      · cases ak <;> rfl
      · by_cases hk : k' = C.M.tm.k₁
        · subst hk; simp [Function.update, mkStk]; rfl
        · simp [Function.update, mkStk, hk, empSub]
  have hlen_in : (bitEncode (xS, wS)).length = 6 * xS.length + 3 * wS.length + 1 := by
    rw [bitEncode_pair_bool, List.length_append, length_delimit,
      OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length,
      OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]
    omega
  change nR ≤ C.M.time.eval (bitEncode (xS, wS)).length at htimeR
  rw [hlen_in] at htimeR
  have h5' : ∃ n ≤ C.M.time.eval (6 * xS.length + 3 * wS.length + 1),
      (flip bind C.N.step)^[n]
        (some (C.liftCfg xS wS pad m (initList C.M.tm ((bitEncode (xS, wS)).map C.M.inputAlphabet.symm)))) =
      some ⟨some (Sum.inl CtrlΛ.afterMR), (none, C.M.tm.initialState),
        C.mkStk [] xS [] wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₁ [C.M.outputAlphabet.symm (C.R (xS, wS))])⟩ :=
    ⟨nR, htimeR, h5⟩
  have h6 : C.N.step ⟨some (Sum.inl CtrlΛ.afterMR), (none, C.M.tm.initialState),
        C.mkStk [] xS [] wS [] pad m [] []
          (Function.update C.empSub C.M.tm.k₁ [C.M.outputAlphabet.symm (C.R (xS, wS))])⟩ =
      some (C.cfg (if C.R (xS, wS) then CtrlΛ.abortClear 0 else CtrlΛ.nextWCarry)
        [] xS [] wS [] pad m [] []) := by
    have hupd_emp : ∀ {_ : DecidableEq C.M.tm.K},
        Function.update
          (Function.update C.empSub C.M.tm.k₁ [C.M.outputAlphabet.symm (C.R (xS, wS))])
          C.M.tm.k₁ [] = C.empSub := by
      intro _
      funext k; by_cases hk : k = C.M.tm.k₁
      · subst hk; simp [Function.update, empSub]
      · simp [Function.update, hk]
    have hupd_emp2 : ∀ {_ : DecidableEq C.M.tm.K},
        Function.update C.empSub C.M.tm.k₁ [] = C.empSub := by
      intro _
      funext k; by_cases hk : k = C.M.tm.k₁
      · subst hk; simp [Function.update, empSub]
      · simp [Function.update, hk]
    change C.N.step (C.cfg CtrlΛ.afterMR [] xS [] wS [] pad m [] []
        (Function.update C.empSub C.M.tm.k₁ [C.M.outputAlphabet.symm (C.R (xS, wS))])) = _
    rw [C.step_cfg]
    cases hR : C.R (xS, wS) <;>
      (simp [prog, TM2.stepAux, cfg, mkStk, C.upd_sub, hupd_emp, hupd_emp2, hR]; rfl)
  have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5') (rIn_single h6)
  exact rIn_mono hchain (by omega)

private lemma nextWRestore_run (xS wS wT : List Bool) (pad m : List Unit) :
    ∃ n ≤ wT.length + 1,
      (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.nextWRestore [] xS [] wS wT pad m [] [])) =
        some (C.cfg CtrlΛ.enumCheckFuel [] xS [] (wT.reverse ++ wS) [] pad m [] []) := by
  induction wT generalizing wS with
  | nil =>
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp]; rfl
  | cons b rest ih =>
    have h1 : C.N.step (C.cfg CtrlΛ.nextWRestore [] xS [] wS (b :: rest) pad m [] []) =
        some (C.cfg CtrlΛ.nextWRestore [] xS [] (b :: wS) rest pad m [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wTmp, C.upd_wStk]; rfl
    have h2 := ih (b :: wS)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma nextWCarry_run (xS wS wT : List Bool) (pad m : List Unit) :
    if wS = List.replicate wS.length true then
      ∃ n ≤ wS.length + 1,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.nextWCarry [] xS [] wS wT pad m [] [])) =
          some (C.cfg CtrlΛ.nextWOverflow [] xS [] [] (List.replicate wS.length false ++ wT) pad m [] [])
    else
      ∃ n ≤ 2 * wS.length + wT.length + 2,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.nextWCarry [] xS [] wS wT pad m [] [])) =
          some (C.cfg CtrlΛ.enumCheckFuel [] xS [] (wT.reverse ++ nextWord wS) [] pad m [] []) := by
  induction wS generalizing wT with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, ↓reduceIte, List.nil_append]
    refine rIn_single ?_
    rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wStk]; rfl
  | cons b rest ih =>
    cases b with
    | false =>
      have hne : (false :: rest) ≠ List.replicate (false :: rest).length true := by
        simp [List.replicate_succ]
      rw [if_neg hne]
      have h1 : C.N.step (C.cfg CtrlΛ.nextWCarry [] xS [] (false :: rest) wT pad m [] []) =
          some (C.cfg CtrlΛ.nextWRestore [] xS [] rest (true :: wT) pad m [] []) := by
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wStk, C.upd_wTmp]; rfl
      have h2 := C.nextWRestore_run xS rest (true :: wT) pad m
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h2
      change ∃ n ≤ _, _ = some (C.cfg CtrlΛ.enumCheckFuel [] xS [] (wT.reverse ++ true :: rest) [] pad m [] [])
      exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
    | true =>
      have h1 : C.N.step (C.cfg CtrlΛ.nextWCarry [] xS [] (true :: rest) wT pad m [] []) =
          some (C.cfg CtrlΛ.nextWCarry [] xS [] rest (false :: wT) pad m [] []) := by
        rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_wStk, C.upd_wTmp]; rfl
      have hrec := ih (false :: wT)
      by_cases hall : rest = List.replicate rest.length true
      · have hall' : (true :: rest) = List.replicate (true :: rest).length true := by
          simp only [List.length_cons, List.replicate_succ]; exact congrArg (true :: ·) hall
        rw [if_pos hall] at hrec
        rw [if_pos hall']
        have hrep : List.replicate rest.length false ++ false :: wT =
            List.replicate (true :: rest).length false ++ wT := by
          simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrec
        exact rIn_mono (rIn_trans (rIn_single h1) hrec) (by simp; omega)
      · have hall' : (true :: rest) ≠ List.replicate (true :: rest).length true := by
          intro heq
          simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at heq
          exact hall heq
        rw [if_neg hall] at hrec
        rw [if_neg hall']
        rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hrec
        exact rIn_mono (rIn_trans (rIn_single h1) hrec) (by simp [nextWord]; omega)

private lemma nextWord_length_of_ne_replicate_true {w : List Bool}
    (h : w ≠ List.replicate w.length true) : (nextWord w).length = w.length := by
  induction w with
  | nil => exact absurd rfl h
  | cons b rest ih =>
    cases b with
    | false => rfl
    | true =>
      have hrest : rest ≠ List.replicate rest.length true := by
        intro heq; apply h; simp only [List.length_cons, List.replicate_succ]; exact congrArg _ heq
      simp only [nextWord, List.length_cons, ih hrest]

private lemma nextWord_replicate_true (k : ℕ) :
    nextWord (List.replicate k true) = List.replicate (k + 1) false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, nextWord, ih]

private lemma enumLoop_run (xS : List Bool) (M_tot : ℕ) (pad : List Unit) (j : ℕ)
    (hj : j < 2 ^ (M_tot + 1) - 1) :
    let w := nextWord^[j] []
    let m := List.replicate (M_tot - w.length) ()
    let T_iter := 4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)
    if (2 ^ (M_tot + 1) - 1 - j) ≤ pad.length ∧
        ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false then
      ∃ n ≤ (pad.length + 1) * T_iter + M_tot + pad.length + 2 * xS.length + 10,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.enumCheckFuel [] xS [] w [] pad m [] [])) =
          some (haltList C.N (bitEncode xS))
    else
      ∃ n ≤ (pad.length + 1) * T_iter + xS.length + M_tot + pad.length + 15,
        (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.enumCheckFuel [] xS [] w [] pad m [] [])) =
          some (haltList C.N (bitEncode C.a)) := by
  dsimp only
  induction pad generalizing j with
  | nil =>
    have hrem_pos : 0 < 2 ^ (M_tot + 1) - 1 - j := by omega
    have hcond : ¬ ((2 ^ (M_tot + 1) - 1 - j) ≤ ([] : List Unit).length ∧
        ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) := by
      simp; omega
    rw [if_neg hcond]
    have h1 : C.N.step (C.cfg CtrlΛ.enumCheckFuel [] xS [] (nextWord^[j] []) [] []
          (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) =
        some (C.cfg (CtrlΛ.abortClear 0) [] xS [] (nextWord^[j] []) [] []
          (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_padStk]; rfl
    have h2 := C.abort_run [] xS [] (nextWord^[j] []) [] []
      (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []
    have hw_le : (nextWord^[j] []).length ≤ M_tot := nextWord_length_le_of_lt hj
    rw [List.length_replicate] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)
  | cons _ pad' ih =>
    have hw_le : (nextWord^[j] []).length ≤ M_tot := nextWord_length_le_of_lt hj
    have h1 : C.N.step (C.cfg CtrlΛ.enumCheckFuel [] xS [] (nextWord^[j] []) [] (() :: pad')
          (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) =
        some (C.cfg CtrlΛ.loadWRev [] xS [] (nextWord^[j] []) [] pad'
          (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) := by
      rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_padStk]; rfl
    have hcall := C.callMR_run xS (nextWord^[j] []) pad'
      (List.replicate (M_tot - (nextWord^[j] []).length) ())
    have htime_mono : C.M.time.eval (6 * xS.length + 3 * (nextWord^[j] []).length + 1) ≤
        C.M.time.eval (6 * xS.length + 3 * M_tot + 1) :=
      eval_mono C.M.time (by omega)
    cases hRj : C.R (xS, nextWord^[j] []) with
    | true =>
      rw [hRj, if_pos rfl] at hcall
      have hcond : ¬ ((2 ^ (M_tot + 1) - 1 - j) ≤ (() :: pad').length ∧
          ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) := by
        rintro ⟨_, hall⟩
        have := hall j le_rfl hj
        rw [hRj] at this; cases this
      rw [if_neg hcond]
      have habort := C.abort_run [] xS [] (nextWord^[j] []) [] pad'
        (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []
      rw [List.length_replicate] at habort
      have hchain := rIn_trans (rIn_trans (rIn_single h1) hcall) habort
      have hT_le : (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) ≤
          ((() :: pad').length + 1) *
            (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) :=
        Nat.le_mul_of_pos_left _ (by simp)
      simp only [List.length_cons] at hT_le
      exact rIn_mono hchain (by simp only [List.length_nil, List.length_cons]; omega)
    | false =>
      rw [hRj, if_neg Bool.false_ne_true] at hcall
      have hcarry := C.nextWCarry_run xS (nextWord^[j] []) [] pad'
        (List.replicate (M_tot - (nextWord^[j] []).length) ())
      by_cases hall_true : nextWord^[j] [] = List.replicate (nextWord^[j] []).length true
      · rw [if_pos hall_true] at hcarry
        rw [List.append_nil] at hcarry
        by_cases hlast : M_tot = (nextWord^[j] []).length
        · have hrep0 : M_tot - (nextWord^[j] []).length = 0 := by omega
          have hj_last : j = 2 ^ (M_tot + 1) - 2 := by
            rw [← nextWord_eq_replicate_true_iff hj, hall_true, ← hlast]
          have hcond : (2 ^ (M_tot + 1) - 1 - j) ≤ (() :: pad').length ∧
              ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false := by
            refine ⟨by simp; omega, fun i hji hi => ?_⟩
            have : i = j := by omega
            subst this; exact hRj
          rw [if_pos hcond]
          have hover : C.N.step (C.cfg CtrlΛ.nextWOverflow [] xS [] []
                (List.replicate (nextWord^[j] []).length false) pad'
                (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) =
              some (C.cfg CtrlΛ.succeedClearW [] xS [] []
                (List.replicate (nextWord^[j] []).length false) pad' [] [] []) := by
            rw [hrep0]
            rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_mStk]; rfl
          have hsuc := C.succeed_run xS (List.replicate (nextWord^[j] []).length false) pad'
          rw [List.length_replicate] at hsuc
          have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_single h1) hcall) hcarry)
            (rIn_single hover)) hsuc
          have hT_le : (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) ≤
              ((() :: pad').length + 1) *
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) :=
            Nat.le_mul_of_pos_left _ (by simp)
          simp only [List.length_cons] at hT_le
          exact rIn_mono hchain (by simp only [List.length_cons]; omega)
        · have hpos_m : 0 < M_tot - (nextWord^[j] []).length := by omega
          have hrep_succ : List.replicate (M_tot - (nextWord^[j] []).length) () =
              () :: List.replicate (M_tot - (nextWord^[j] []).length - 1) () := by
            cases hm : M_tot - (nextWord^[j] []).length with
            | zero => omega
            | succ k => simp [List.replicate_succ]
          have hover : C.N.step (C.cfg CtrlΛ.nextWOverflow [] xS [] []
                (List.replicate (nextWord^[j] []).length false) pad'
                (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] []) =
              some (C.cfg CtrlΛ.nextWRestore [] xS [] []
                (List.replicate ((nextWord^[j] []).length + 1) false) pad'
                (List.replicate (M_tot - (nextWord^[j] []).length - 1) ()) [] []) := by
            rw [hrep_succ]
            rw [C.step_cfg]; simp [prog, TM2.stepAux, cfg, mkStk, C.upd_mStk, C.upd_wTmp,
              List.replicate_succ]; rfl
          have hrest := C.nextWRestore_run xS [] (List.replicate ((nextWord^[j] []).length + 1) false)
            pad' (List.replicate (M_tot - (nextWord^[j] []).length - 1) ())
          rw [List.reverse_replicate, List.append_nil, List.length_replicate] at hrest
          have hnext_w : List.replicate ((nextWord^[j] []).length + 1) false = nextWord^[j + 1] [] := by
            conv_rhs => rw [Function.iterate_succ_apply', hall_true, nextWord_replicate_true]
          have hnext_len : (nextWord^[j + 1] []).length = (nextWord^[j] []).length + 1 := by
            rw [← hnext_w, List.length_replicate]
          have hj1 : j + 1 < 2 ^ (M_tot + 1) - 1 := by
            by_contra hge
            have hj_eq : j = 2 ^ (M_tot + 1) - 2 := by omega
            have hrepl := (nextWord_eq_replicate_true_iff hj).mpr hj_eq
            have := congrArg List.length hrepl
            rw [List.length_replicate] at this
            exact hlast this.symm
          have hrec := ih (j + 1) hj1
          have hpre := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_single h1) hcall) hcarry)
            (rIn_single hover)) hrest
          rw [hnext_w, show M_tot - (nextWord^[j] []).length - 1 = M_tot - (nextWord^[j + 1] []).length by omega] at hpre
          have hpre_le : 1 + (2 * (nextWord^[j] []).length + 2 * xS.length + 5 +
              C.M.time.eval (6 * xS.length + 3 * (nextWord^[j] []).length + 1)) +
              ((nextWord^[j] []).length + 1) + 1 + ((nextWord^[j] []).length + 1 + 1) ≤
              4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1) := by
            omega
          have hiff : ((2 ^ (M_tot + 1) - 1 - j) ≤ (() :: pad').length ∧
              ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) ↔
              ((2 ^ (M_tot + 1) - 1 - (j + 1)) ≤ pad'.length ∧
              ∀ i, j + 1 ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) := by
            simp only [List.length_cons]
            constructor
            · rintro ⟨hlen, hall⟩; exact ⟨by omega, fun i hi1 hi2 => hall i (by omega) hi2⟩
            · rintro ⟨hlen, hall⟩
              refine ⟨by omega, fun i hi1 hi2 => ?_⟩
              by_cases heq : i = j
              · subst heq; exact hRj
              · exact hall i (by omega) hi2
          by_cases hcond : (2 ^ (M_tot + 1) - 1 - (j + 1)) ≤ pad'.length ∧
              ∀ i, j + 1 ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false
          · rw [if_pos (hiff.mpr hcond)]
            rw [if_pos hcond] at hrec
            have hfull := rIn_trans hpre hrec
            have hmul : ((() :: pad').length + 1) *
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) =
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) +
                (pad'.length + 1) *
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) := by
              simp only [List.length_cons]; ring
            exact rIn_mono hfull (by simp only [List.length_cons] at hmul ⊢; omega)
          · rw [if_neg (fun h => hcond (hiff.mp h))]
            rw [if_neg hcond] at hrec
            have hfull := rIn_trans hpre hrec
            have hmul : ((() :: pad').length + 1) *
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) =
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) +
                (pad'.length + 1) *
                (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) := by
              simp only [List.length_cons]; ring
            exact rIn_mono hfull (by simp only [List.length_cons] at hmul ⊢; omega)
      · rw [if_neg hall_true] at hcarry
        rw [List.reverse_nil, List.nil_append, List.length_nil] at hcarry
        have hnext_w : nextWord (nextWord^[j] []) = nextWord^[j + 1] [] :=
          (Function.iterate_succ_apply' nextWord j []).symm
        have hnext_len : (nextWord^[j + 1] []).length = (nextWord^[j] []).length := by
          rw [← hnext_w, nextWord_length_of_ne_replicate_true hall_true]
        have hj1 : j + 1 < 2 ^ (M_tot + 1) - 1 := by
          by_contra hge
          have hj_eq : j = 2 ^ (M_tot + 1) - 2 := by omega
          have hrepl := (nextWord_eq_replicate_true_iff hj).mpr hj_eq
          have hlen_m : (nextWord^[j] []).length = M_tot := by rw [hrepl, List.length_replicate]
          rw [← hlen_m] at hrepl
          exact hall_true hrepl
        have hrec := ih (j + 1) hj1
        have hpre := rIn_trans (rIn_trans (rIn_single h1) hcall) hcarry
        have hpre_le : 1 + (2 * (nextWord^[j] []).length + 2 * xS.length + 5 +
            C.M.time.eval (6 * xS.length + 3 * (nextWord^[j] []).length + 1)) +
            (2 * (nextWord^[j] []).length + 0 + 2) ≤
            4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1) := by
          omega
        have hpre' : ∃ n ≤ 4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1),
            (flip bind C.N.step)^[n] (some (C.cfg CtrlΛ.enumCheckFuel [] xS [] (nextWord^[j] []) []
              (() :: pad') (List.replicate (M_tot - (nextWord^[j] []).length) ()) [] [])) =
              some (C.cfg CtrlΛ.enumCheckFuel [] xS [] (nextWord^[j + 1] []) [] pad'
                (List.replicate (M_tot - (nextWord^[j + 1] []).length) ()) [] []) := by
          obtain ⟨np, hnp, hep⟩ := rIn_mono hpre hpre_le
          refine ⟨np, hnp, ?_⟩
          conv at hep => rhs; rw [hnext_w, ← hnext_len]
          exact hep
        have hiff : ((2 ^ (M_tot + 1) - 1 - j) ≤ (() :: pad').length ∧
            ∀ i, j ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) ↔
            ((2 ^ (M_tot + 1) - 1 - (j + 1)) ≤ pad'.length ∧
            ∀ i, j + 1 ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false) := by
          simp only [List.length_cons]
          constructor
          · rintro ⟨hlen, hall⟩; exact ⟨by omega, fun i hi1 hi2 => hall i (by omega) hi2⟩
          · rintro ⟨hlen, hall⟩
            refine ⟨by omega, fun i hi1 hi2 => ?_⟩
            by_cases heq : i = j
            · subst heq; exact hRj
            · exact hall i (by omega) hi2
        by_cases hcond : (2 ^ (M_tot + 1) - 1 - (j + 1)) ≤ pad'.length ∧
            ∀ i, j + 1 ≤ i → i < 2 ^ (M_tot + 1) - 1 → C.R (xS, nextWord^[i] []) = false
        · rw [if_pos (hiff.mpr hcond)]
          rw [if_pos hcond] at hrec
          have hfull := rIn_trans hpre' hrec
          have hmul : ((() :: pad').length + 1) *
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) =
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) +
              (pad'.length + 1) *
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) := by
            simp only [List.length_cons]; ring
          exact rIn_mono hfull (by simp only [List.length_cons] at hmul ⊢; omega)
        · rw [if_neg (fun h => hcond (hiff.mp h))]
          rw [if_neg hcond] at hrec
          have hfull := rIn_trans hpre' hrec
          have hmul : ((() :: pad').length + 1) *
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) =
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) +
              (pad'.length + 1) *
              (4 * M_tot + 2 * xS.length + 12 + C.M.time.eval (6 * xS.length + 3 * M_tot + 1)) := by
            simp only [List.length_cons]; ring
          exact rIn_mono hfull (by simp only [List.length_cons] at hmul ⊢; omega)

/- #### Part 4: Polynomial time bound and `TM2ComputableInPolyTime` -/

private lemma baselineF_isPolyTime : IsPolyTime (baselineF C.p C.R C.a) := by
  let P_B : Polynomial ℕ := Polynomial.X + Polynomial.C (C.p.eval 1)
  let P_poly : Polynomial ℕ :=
    Polynomial.C (C.d + 1) *
      (Polynomial.C (C.d + 2) * ((P_B + 1) * (2 * Polynomial.X + 5) + 5) + P_B + 5) +
      4 * P_B + Polynomial.X + 25
  let P_iter : Polynomial ℕ :=
    4 * P_B + 2 * Polynomial.X + 12 + C.M.time.comp (6 * Polynomial.X + 3 * P_B + 1)
  let P_time : Polynomial ℕ :=
    3 * Polynomial.X + 20 + P_poly + (Polynomial.X + 1) * P_iter + P_B + 3 * Polynomial.X + 20
  refine ⟨{
    tm := C.N
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P_time
    outputsFun := fun v => ?_ }⟩
  have hin : (bitEncode v).map (Equiv.refl Bool).symm = bitEncode v := by simp
  have hout : (bitEncode (baselineF C.p C.R C.a v)).map (Equiv.refl Bool).symm =
      bitEncode (baselineF C.p C.R C.a v) := by simp
  have hex_run : ∃ n ≤ P_time.eval (bitEncode v).length,
      (flip bind C.N.step)^[n] (some (initList C.N (bitEncode v))) =
        some (haltList C.N (bitEncode (baselineF C.p C.R C.a v))) := by
    let L := (bitEncode v).length
    have hv_le_L : v.length ≤ L := by
      dsimp only [L]; rw [OMA.R_ComplexityTheory_NP_ne_coNP_R1.word_encoding_length]; omega
    rw [C.initList_N]
    have hparse := C.parseTag_run v []
    unfold baselineF
    cases hu : undelimit v with
    | none =>
      rw [hu] at hparse
      simp only [List.length_nil] at hparse
      refine rIn_mono hparse ?_
      dsimp only [P_time, P_poly, P_iter, P_B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    | some xp =>
      rw [hu] at hparse
      rcases xp with ⟨x, pad⟩
      dsimp only at hparse ⊢
      rw [List.append_nil] at hparse
      have hlen_xp := undelimit_lengths hu
      have hx_le_L : x.length ≤ L := by omega
      have hpad_le_L : pad.length ≤ L := by omega
      have hrev := C.revX_run (bitEncode pad) [] x.reverse
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hrev
      have hunp := C.unpackPad_run pad x []
      rw [List.append_nil] at hunp
      have hpre1 := rIn_trans (rIn_trans hparse hrev) hunp
      let B₀ := L + C.p.eval 1
      have hB₀_eq : B₀ = P_B.eval L := by
        simp [B₀, P_B]
      have hte1_0 : tailEval C.p 1 0 = C.p.eval 1 := by
        simp [tailEval, Nat.Ico_zero_eq_range, Polynomial.eval_eq_sum_range]
      have hpoly := C.polyPhase_run ⟨0, Nat.zero_lt_succ _⟩ x (List.replicate pad.length ()) [] B₀
        (by rw [List.length_replicate, List.length_nil, hte1_0]; dsimp only [B₀]; omega)
      have htf0 : tailFuel C.p x.length 0 = polyFuel C.p x.length := by
        simp [tailFuel, polyFuel, Nat.Ico_zero_eq_range]
      have hte0 : tailEval C.p x.length 0 = C.p.eval x.length := by
        simp [tailEval, Nat.Ico_zero_eq_range, Polynomial.eval_eq_sum_range]
      rw [htf0, hte0, List.length_replicate] at hpoly
      have hP_poly_ge : (C.d + 1 - 0) * ((C.d + 2) * ((B₀ + 1) * (2 * x.length + 5) + 5) + B₀ + 5) +
          4 * B₀ + x.length + 25 ≤ P_poly.eval L := by
        simp only [Nat.sub_zero]
        dsimp only [P_poly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, ← hB₀_eq]
        have h1 : (B₀ + 1) * (2 * x.length + 5) ≤ (B₀ + 1) * (2 * L + 5) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (C.d + 2) * ((B₀ + 1) * (2 * x.length + 5) + 5) ≤
            (C.d + 2) * ((B₀ + 1) * (2 * L + 5) + 5) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (C.d + 1) * ((C.d + 2) * ((B₀ + 1) * (2 * x.length + 5) + 5) + B₀ + 5) ≤
            (C.d + 1) * ((C.d + 2) * ((B₀ + 1) * (2 * L + 5) + 5) + B₀ + 5) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      by_cases hpf : polyFuel C.p x.length ≤ pad.length
      · rw [if_pos hpf] at hpoly
        rw [List.append_nil] at hpoly
        have hM_le_B₀ : C.p.eval x.length ≤ B₀ := by
          have hsum_le : C.p.eval x.length ≤ polyFuel C.p x.length + C.p.eval 1 := by
            rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
            unfold polyFuel
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            cases k with
            | zero => simp
            | succ k' =>
              have hmem : k' ∈ Finset.range (k' + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
              have hle := Finset.single_le_sum
                (f := fun r => C.p.coeff (k' + 1) * x.length ^ (r + 1))
                (fun _ _ => Nat.zero_le _) hmem
              omega
          dsimp only [B₀]; omega
        have hpow_pos : 0 < 2 ^ (C.p.eval x.length + 1) - 1 := by
          have : 2 ≤ 2 ^ (C.p.eval x.length + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (C.p.eval x.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have henum := C.enumLoop_run x (C.p.eval x.length)
          ((List.replicate pad.length ()).drop (polyFuel C.p x.length)) 0 hpow_pos
        simp only [Function.iterate_zero, id_eq, List.length_nil, Nat.sub_zero,
          List.length_drop, List.length_replicate, Nat.zero_le, forall_const] at henum
        have hP_iter_ge : 4 * C.p.eval x.length + 2 * x.length + 12 +
            C.M.time.eval (6 * x.length + 3 * C.p.eval x.length + 1) ≤ P_iter.eval L := by
          dsimp only [P_iter]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, ← hB₀_eq]
          have hm := eval_mono C.M.time (show 6 * x.length + 3 * C.p.eval x.length + 1 ≤
            6 * L + 3 * B₀ + 1 by omega)
          omega
        have hiff : (polyFuel C.p x.length + (2 ^ (C.p.eval x.length + 1) - 1) ≤ pad.length ∧
            ∀ j < 2 ^ (C.p.eval x.length + 1) - 1, C.R (x, nextWord^[j] []) = false) ↔
            (2 ^ (C.p.eval x.length + 1) - 1 ≤ pad.length - polyFuel C.p x.length ∧
            ∀ i < 2 ^ (C.p.eval x.length + 1) - 1, C.R (x, nextWord^[i] []) = false) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        have hmul_iter : (pad.length - polyFuel C.p x.length + 1) *
            (4 * C.p.eval x.length + 2 * x.length + 12 +
              C.M.time.eval (6 * x.length + 3 * C.p.eval x.length + 1)) ≤
            (L + 1) * P_iter.eval L :=
          Nat.mul_le_mul (by omega) hP_iter_ge
        by_cases hcond : polyFuel C.p x.length + (2 ^ (C.p.eval x.length + 1) - 1) ≤ pad.length ∧
            ∀ j < 2 ^ (C.p.eval x.length + 1) - 1, C.R (x, nextWord^[j] []) = false
        · rw [if_pos hcond]
          rw [if_pos (hiff.mp hcond)] at henum
          have hfull := rIn_trans (rIn_trans hpre1 hpoly) henum
          refine rIn_mono hfull ?_
          change _ ≤ P_time.eval L
          dsimp only [P_time]
          simp only [Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, ← hB₀_eq]
          omega
        · rw [if_neg hcond]
          rw [if_neg (fun h => hcond (hiff.mpr h))] at henum
          have hfull := rIn_trans (rIn_trans hpre1 hpoly) henum
          refine rIn_mono hfull ?_
          change _ ≤ P_time.eval L
          dsimp only [P_time]
          simp only [Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, ← hB₀_eq]
          omega
      · rw [if_neg hpf] at hpoly
        have hcond : ¬ (polyFuel C.p x.length + (2 ^ (C.p.eval x.length + 1) - 1) ≤ pad.length ∧
            ∀ j < 2 ^ (C.p.eval x.length + 1) - 1, C.R (x, nextWord^[j] []) = false) := by
          rintro ⟨h1, _⟩; omega
        rw [if_neg hcond]
        have hfull := rIn_trans hpre1 hpoly
        refine rIn_mono hfull ?_
        change _ ≤ P_time.eval L
        dsimp only [P_time]
        simp only [Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, ← hB₀_eq]
        omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hex_run
    refine ⟨⟨⟨n, ?_⟩, hle⟩⟩
    convert he using 2
    · exact congrArg (some ∘ initList C.N) hin
    · exact congrArg (some ∘ haltList C.N) hout)

end

end MachCtx

end CoNPProofSystem

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H1 := by
  intro L a hL ha
  obtain ⟨p, R, hR, hspec⟩ := hL
  obtain ⟨M⟩ := hR
  have hspec' : ∀ x, L x = true ↔ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x
    have h := hspec x
    change (!L x) = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true at h
    constructor
    · intro hx w hw
      by_contra hRt
      have hRt' : R (x, w) = true := by cases hR' : R (x, w) <;> simp_all
      have hnot := h.mpr ⟨w, hw, hRt'⟩
      rw [hx] at hnot
      simp at hnot
    · intro hall
      by_contra hx
      have hx' : L x = false := by cases hLx : L x <;> simp_all
      have hnot : (!L x) = true := by simp [hx']
      obtain ⟨w, hw, hRw⟩ := h.mp hnot
      have := hall w hw
      rw [hRw] at this
      cases this
  let ctx : CoNPProofSystem.MachCtx := ⟨p, R, a, M⟩
  exact ⟨CoNPProofSystem.baselineF p R a, ctx.baselineF_isPolyTime,
    CoNPProofSystem.baselineF_spec ha hspec'⟩




