import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H2`

Given `c : ℕ` and a polynomial-time decider `T ∈ P` (with machine `MT`), we construct a
polynomial-time `FinTM2` deciding
```
fun x : List Bool =>
  let n := x.length
  let B := n ^ c + c
  let cn := ((List.range B).filter fun k =>
    T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
  decide (∃ j ∈ List.range cn,
    x = List.ofFn fun i : Fin n =>
      T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (j + 1) i.val)) true))
```
by embedding `MT.tm` as an oracle subroutine called `B + cn * n` times on unary inputs computed
via a reusable unary `Nat.pair` subroutine.
-/

namespace OMA.PneNPR16H3R1H4R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1 (eval_mono_nat)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_replicate_true_succ (n : ℕ) :
    bitEncode (List.replicate (n + 1) true) =
    true :: true :: false :: bitEncode (List.replicate n true) := rfl

private lemma nat_pair_le_sq (a b : ℕ) : Nat.pair a b ≤ (a + b + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs with h
  · nlinarith
  · nlinarith

private lemma nat_pair_mono_bound (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Nat.pair a b ≤ (2 * M + 1) ^ 2 := by
  have h1 := nat_pair_le_sq a b
  have h2 : a + b + 1 ≤ 2 * M + 1 := by omega
  exact h1.trans (Nat.pow_le_pow_left h2 2)

private inductive PK
  | inp | xDone | nStk | bRem | kCur | cnStk | iCur
  | pA | pB | pT1 | pT2 | pOut | pHold | out
  deriving DecidableEq

private instance : Fintype PK where
  elems := {.inp, .xDone, .nStk, .bRem, .kCur, .cnStk, .iCur,
    .pA, .pB, .pT1, .pT2, .pOut, .pHold, .out}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp

private def pkOfFin : Fin 13 → PK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .xDone | ⟨2, _⟩ => .nStk | ⟨3, _⟩ => .bRem
  | ⟨4, _⟩ => .kCur | ⟨5, _⟩ => .cnStk | ⟨6, _⟩ => .iCur | ⟨7, _⟩ => .pA
  | ⟨8, _⟩ => .pB | ⟨9, _⟩ => .pT1 | ⟨10, _⟩ => .pT2 | ⟨11, _⟩ => .pOut
  | ⟨12, _⟩ => .pHold

private structure PreStks where
  inp : List Bool := []
  xDone : List Bool := []
  nStk : List Bool := []
  bRem : List Bool := []
  kCur : List Bool := []
  cnStk : List Bool := []
  iCur : List Bool := []
  pA : List Bool := []
  pB : List Bool := []
  pT1 : List Bool := []
  pT2 : List Bool := []
  pOut : List Bool := []
  pHold : List Bool := []
  out : List Bool := []

private def PreStks.get (st : PreStks) : PK → List Bool
  | .inp => st.inp | .xDone => st.xDone | .nStk => st.nStk | .bRem => st.bRem
  | .kCur => st.kCur | .cnStk => st.cnStk | .iCur => st.iCur | .pA => st.pA
  | .pB => st.pB | .pT1 => st.pT1 | .pT2 => st.pT2 | .pOut => st.pOut
  | .pHold => st.pHold | .out => st.out

private def PreStks.set (st : PreStks) : PK → List Bool → PreStks
  | .inp, v => { st with inp := v }
  | .xDone, v => { st with xDone := v }
  | .nStk, v => { st with nStk := v }
  | .bRem, v => { st with bRem := v }
  | .kCur, v => { st with kCur := v }
  | .cnStk, v => { st with cnStk := v }
  | .iCur, v => { st with iCur := v }
  | .pA, v => { st with pA := v }
  | .pB, v => { st with pB := v }
  | .pT1, v => { st with pT1 := v }
  | .pT2, v => { st with pT2 := v }
  | .pOut, v => { st with pOut := v }
  | .pHold, v => { st with pHold := v }
  | .out, v => { st with out := v }

private lemma PreStks.get_set_self (st : PreStks) (p : PK) (v : List Bool) :
    (st.set p v).get p = v := by
  cases p <;> rfl

private lemma PreStks.get_set_ne (st : PreStks) {p q : PK} (h : p ≠ q) (v : List Bool) :
    (st.set p v).get q = st.get q := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h

private lemma PreStks.set_set_self (st : PreStks) (p : PK) (v w : List Bool) :
    (st.set p v).set p w = st.set p w := by
  cases p <;> rfl

private lemma PreStks.set_get_self (st : PreStks) (p : PK) :
    st.set p (st.get p) = st := by
  cases p <;> rfl

private def PreStks.totalLen (st : PreStks) : ℕ :=
  st.inp.length + st.xDone.length + st.nStk.length + st.bRem.length +
  st.kCur.length + st.cnStk.length + st.iCur.length + st.pA.length +
  st.pB.length + st.pT1.length + st.pT2.length + st.pOut.length + st.pHold.length

private inductive RLab (c : ℕ)
  | decodeX | revX
  | powMove (idx : Fin c) | powOuter (idx : Fin c) | powCopy (idx : Fin c) | powRest (idx : Fin c)
  | powAddC
  | censusNext | drainKCur | copyCnMove | copyCnRest
  | bitNextJ | bitNextI | drainI | restoreX
  | copyNMove | copyNRest | copySecondMove | copySecondRest
  | copyJMove | copyJRest | copyIMove | copyIRest
  | pairCmp | pairDrainA | pairDrainB | pairMoveT1Out | pairMoveT2Out
  | pairDupLt | pairDupGe | sqOuter | sqCopy | sqRest | sqDrainB
  | moveOutToHold | moveHoldToA | moveOutToB
  | emitMTInput | afterMT
  | drainAll (idx : Fin 13)
  deriving DecidableEq

private def rLabEquiv (c : ℕ) :
    RLab c ≃ Fin 35 ⊕ (Fin 4 × Fin c) ⊕ Fin 13 where
  toFun
    | .decodeX => .inl 0 | .revX => .inl 1 | .powAddC => .inl 2
    | .censusNext => .inl 3 | .drainKCur => .inl 4 | .copyCnMove => .inl 5 | .copyCnRest => .inl 6
    | .bitNextJ => .inl 7 | .bitNextI => .inl 8 | .drainI => .inl 9 | .restoreX => .inl 10
    | .copyNMove => .inl 11 | .copyNRest => .inl 12 | .copySecondMove => .inl 13 | .copySecondRest => .inl 14
    | .copyJMove => .inl 15 | .copyJRest => .inl 16 | .copyIMove => .inl 17 | .copyIRest => .inl 18
    | .pairCmp => .inl 19 | .pairDrainA => .inl 20 | .pairDrainB => .inl 21
    | .pairMoveT1Out => .inl 22 | .pairMoveT2Out => .inl 23 | .pairDupLt => .inl 24 | .pairDupGe => .inl 25
    | .sqOuter => .inl 26 | .sqCopy => .inl 27 | .sqRest => .inl 28 | .sqDrainB => .inl 29
    | .moveOutToHold => .inl 30 | .moveHoldToA => .inl 31 | .moveOutToB => .inl 32
    | .emitMTInput => .inl 33 | .afterMT => .inl 34
    | .powMove idx => .inr (.inl (0, idx))
    | .powOuter idx => .inr (.inl (1, idx))
    | .powCopy idx => .inr (.inl (2, idx))
    | .powRest idx => .inr (.inl (3, idx))
    | .drainAll idx => .inr (.inr idx)
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeX | 1 => .revX | 2 => .powAddC
      | 3 => .censusNext | 4 => .drainKCur | 5 => .copyCnMove | 6 => .copyCnRest
      | 7 => .bitNextJ | 8 => .bitNextI | 9 => .drainI | 10 => .restoreX
      | 11 => .copyNMove | 12 => .copyNRest | 13 => .copySecondMove | 14 => .copySecondRest
      | 15 => .copyJMove | 16 => .copyJRest | 17 => .copyIMove | 18 => .copyIRest
      | 19 => .pairCmp | 20 => .pairDrainA | 21 => .pairDrainB
      | 22 => .pairMoveT1Out | 23 => .pairMoveT2Out | 24 => .pairDupLt | 25 => .pairDupGe
      | 26 => .sqOuter | 27 => .sqCopy | 28 => .sqRest | 29 => .sqDrainB
      | 30 => .moveOutToHold | 31 => .moveHoldToA | 32 => .moveOutToB
      | 33 => .emitMTInput | _ => .afterMT
    | .inr (.inl (i, idx)) =>
      match i.val with
      | 0 => .powMove idx | 1 => .powOuter idx | 2 => .powCopy idx | _ => .powRest idx
    | .inr (.inr idx) => .drainAll idx
  left_inv := by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
            _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (a | ⟨a, idx⟩ | idx)
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeRLab (c : ℕ) : Fintype (RLab c) :=
  Fintype.ofEquiv _ (rLabEquiv c).symm

section ReconMachine

variable {T : DecisionProblem}
variable (c : ℕ)
variable (MT : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T)

local instance : DecidableEq MT.tm.K := MT.tm.kDecidableEq
local instance : Fintype MT.tm.K := MT.tm.kFin
local instance : Fintype MT.tm.Λ := MT.tm.ΛFin
local instance : Fintype MT.tm.σ := MT.tm.σFin
local instance : Fintype (MT.tm.Γ MT.tm.k₀) := MT.tm.Γk₀Fin

private abbrev RK (MT : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T) := PK ⊕ MT.tm.K

private abbrev RΓ (MT : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T) : RK MT → Type
  | .inl _ => Bool
  | .inr k => MT.tm.Γ k

private abbrev RΛ (c : ℕ) (MT : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T) := RLab c ⊕ MT.tm.Λ

/-- Register: `((phase, matchFlag), .inl (retTag, scratch) | .inr mtState)`. -/
private abbrev Rσ (MT : TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
    (BitstringEncoding.toEncoding : Encoding Bool Bool).encode T) :=
  (Bool × Bool) × ((Fin 3 × Option Bool) ⊕ MT.tm.σ)

private def liftMTStmt :
    TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ → TM2.Stmt (RΓ MT) (RΛ c MT) (Rσ MT)
  | .push k f q =>
      .push (.inr k)
        (fun v => match v.2 with | .inr s => f s | .inl _ => f MT.tm.initialState)
        (liftMTStmt q)
  | .peek k f q =>
      .peek (.inr k)
        (fun v o => (v.1, match v.2 with | .inr s => .inr (f s o) | .inl x => .inl x))
        (liftMTStmt q)
  | .pop k f q =>
      .pop (.inr k)
        (fun v o => (v.1, match v.2 with | .inr s => .inr (f s o) | .inl x => .inl x))
        (liftMTStmt q)
  | .load f q =>
      .load (fun v => (v.1, match v.2 with | .inr s => .inr (f s) | .inl x => .inl x))
        (liftMTStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v.2 with | .inr s => f s | .inl _ => false)
        (liftMTStmt q₁) (liftMTStmt q₂)
  | .goto f =>
      .goto (fun v => match v.2 with | .inr s => .inr (f s) | .inl _ => .inr MT.tm.main)
  | .halt =>
      .load (fun v => (v.1, .inl (0, none))) (.goto fun _ => .inl .afterMT)

private def rRet (v : Rσ MT) : Fin 3 :=
  match v.2 with
  | .inl (r, _) => r
  | .inr _ => 0

private def rScr (v : Rσ MT) : Option Bool :=
  match v.2 with
  | .inl (_, o) => o
  | .inr _ => none

private def setScr (v : Rσ MT) (o : Option Bool) : Rσ MT :=
  (v.1, .inl (rRet MT v, o))

private def pushTruesR (k : PK) : ℕ →
    TM2.Stmt (RΓ MT) (RΛ c MT) (Rσ MT) → TM2.Stmt (RΓ MT) (RΛ c MT) (Rσ MT)
  | 0, q => q
  | n + 1, q => .push (.inl k) (fun _ => true) (pushTruesR k n q)

open Turing.TM2.Stmt in
private def reconProg : RΛ c MT → TM2.Stmt (RΓ MT) (RΛ c MT) (Rσ MT)
  | .inl .decodeX =>
    peek (.inl .inp) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (pop (.inl .inp) (fun v _ => setScr MT v none) <|
       pop (.inl .inp) (fun v o => setScr MT v o) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .xDone) (fun v => (rScr MT v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .decodeX))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .revX))
  | .inl .revX =>
    pop (.inl .xDone) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .inp) (fun v => (rScr MT v).getD false) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .revX))
      (push (.inl .bRem) (fun _ => true) <|
       load (fun _ => ((false, false), .inl (0, none)))
         (if h : 0 < c then goto fun _ => .inl (.powMove ⟨0, h⟩)
          else goto fun _ => .inl .powAddC))
  | .inl (.powMove idx) =>
    pop (.inl .bRem) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pA) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl (.powMove idx)))
      (load (fun v => setScr MT v none) (goto fun _ => .inl (.powOuter idx)))
  | .inl (.powOuter idx) =>
    pop (.inl .pA) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl (.powCopy idx)))
      (load (fun v => setScr MT v none)
        (if h : idx.val + 1 < c then goto fun _ => .inl (.powMove ⟨idx.val + 1, h⟩)
         else goto fun _ => .inl .powAddC))
  | .inl (.powCopy idx) =>
    pop (.inl .nStk) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .bRem) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl (.powCopy idx)))
      (load (fun v => setScr MT v none) (goto fun _ => .inl (.powRest idx)))
  | .inl (.powRest idx) =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl (.powRest idx)))
      (load (fun v => setScr MT v none) (goto fun _ => .inl (.powOuter idx)))
  | .inl .powAddC =>
    pushTruesR c MT .bRem c (goto fun _ => .inl .censusNext)
  | .inl .censusNext =>
    pop (.inl .bRem) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .kCur) (fun _ => true) <|
       load (fun _ => ((false, false), .inl (0, none))) (goto fun _ => .inl .copyNMove))
      (load (fun _ => ((false, false), .inl (0, none))) (goto fun _ => .inl .drainKCur))
  | .inl .drainKCur =>
    pop (.inl .kCur) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl .drainKCur))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyCnMove))
  | .inl .copyCnMove =>
    pop (.inl .cnStk) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .bRem) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyCnMove))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyCnRest))
  | .inl .copyCnRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .cnStk) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyCnRest))
      (load (fun _ => ((true, false), .inl (0, none))) (goto fun _ => .inl .bitNextJ))
  | .inl .bitNextJ =>
    pop (.inl .bRem) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .kCur) (fun _ => true) <|
       load (fun _ => ((true, true), .inl (0, none))) (goto fun _ => .inl .bitNextI))
      (load (fun _ => ((true, false), .inl (0, none))) (goto fun _ => .inl (.drainAll 0)))
  | .inl .bitNextI =>
    peek (.inl .inp) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => (v.1, .inl (0, none))) (goto fun _ => .inl .copyNMove))
      (branch (fun v => v.1.2)
         (load (fun _ => ((true, true), .inl (0, none))) (goto fun _ => .inl (.drainAll 0)))
         (load (fun _ => ((true, false), .inl (0, none))) (goto fun _ => .inl .drainI)))
  | .inl .drainI =>
    pop (.inl .iCur) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl .drainI))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .restoreX))
  | .inl .restoreX =>
    pop (.inl .xDone) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .inp) (fun v => (rScr MT v).getD false) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .restoreX))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .bitNextJ))
  -- Copy `nStk` to `pA` (via `pT1`)
  | .inl .copyNMove =>
    pop (.inl .nStk) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .pA) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyNMove))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyNRest))
  | .inl .copyNRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyNRest))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondMove))
  -- Copy `kCur` (if phase=false) or `cnStk` (if phase=true) to `pB` (via `pT1`), then `pairCmp` with ret=0
  | .inl .copySecondMove =>
    branch (fun v => v.1.1)
      (pop (.inl .cnStk) (fun v o => setScr MT v o) <|
       branch (fun v => (rScr MT v).isSome)
         (push (.inl .pT1) (fun _ => true) <|
          push (.inl .pB) (fun _ => true) <|
          load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondMove))
         (load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondRest)))
      (pop (.inl .kCur) (fun v o => setScr MT v o) <|
       branch (fun v => (rScr MT v).isSome)
         (push (.inl .pT1) (fun _ => true) <|
          push (.inl .pB) (fun _ => true) <|
          load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondMove))
         (load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondRest)))
  | .inl .copySecondRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (branch (fun v => v.1.1)
         (push (.inl .cnStk) (fun _ => true) <|
          load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondRest))
         (push (.inl .kCur) (fun _ => true) <|
          load (fun v => setScr MT v none) (goto fun _ => .inl .copySecondRest)))
      (load (fun v => (v.1, .inl (0, none))) (goto fun _ => .inl .pairCmp))
  -- Copy `kCur` (`jCur`) to `pA` and `iCur` to `pB`, then `pairCmp` with ret=1
  | .inl .copyJMove =>
    pop (.inl .kCur) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .pA) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyJMove))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyJRest))
  | .inl .copyJRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .kCur) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyJRest))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyIMove))
  | .inl .copyIMove =>
    pop (.inl .iCur) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .pB) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyIMove))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .copyIRest))
  | .inl .copyIRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .iCur) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .copyIRest))
      (load (fun v => (v.1, .inl (1, none))) (goto fun _ => .inl .pairCmp))
  -- Reusable unary `Nat.pair pA pB -> pOut`, dispatching on `rRet`
  | .inl .pairCmp =>
    peek (.inl .pB) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (peek (.inl .pA) (fun v o => setScr MT v o) <|
       branch (fun v => (rScr MT v).isSome)
         (pop (.inl .pA) (fun v _ => v) <|
          pop (.inl .pB) (fun v _ => setScr MT v none) <|
          push (.inl .pT1) (fun _ => true) <|
          push (.inl .pT2) (fun _ => true) <|
          goto fun _ => .inl .pairCmp)
         (load (fun v => setScr MT v none) (goto fun _ => .inl .pairDrainB)))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .pairDrainA))
  | .inl .pairDrainB => -- `a < b`: move remaining `pB` into `pT2`
    pop (.inl .pB) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT2) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairDrainB))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .pairMoveT1Out))
  | .inl .pairMoveT1Out => -- `a < b`: move `pT1` (`a`) to `pOut`
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pOut) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairMoveT1Out))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .pairDupLt))
  | .inl .pairDupLt => -- `a < b`: duplicate `pT2` (`b`) to `pA` and `pB`
    pop (.inl .pT2) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pA) (fun _ => true) <|
       push (.inl .pB) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairDupLt))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqOuter))
  | .inl .pairDrainA => -- `b ≤ a`: move remaining `pA` into `pT1`
    pop (.inl .pA) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairDrainA))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .pairMoveT2Out))
  | .inl .pairMoveT2Out => -- `b ≤ a`: move `pT2` (`b`) to `pOut`
    pop (.inl .pT2) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pOut) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairMoveT2Out))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .pairDupGe))
  | .inl .pairDupGe => -- `b ≤ a`: duplicate `pT1` (`a`) to `pA`, `pB`, AND `pOut`
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pA) (fun _ => true) <|
       push (.inl .pB) (fun _ => true) <|
       push (.inl .pOut) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .pairDupGe))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqOuter))
  | .inl .sqOuter =>
    pop (.inl .pA) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqCopy))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqDrainB))
  | .inl .sqCopy =>
    pop (.inl .pB) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pT1) (fun _ => true) <|
       push (.inl .pOut) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .sqCopy))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqRest))
  | .inl .sqRest =>
    pop (.inl .pT1) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pB) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .sqRest))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqOuter))
  | .inl .sqDrainB =>
    pop (.inl .pB) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl .sqDrainB))
      (load (fun v => setScr MT v none) <|
       goto fun v =>
         match rRet MT v with
         | ⟨0, _⟩ => .inl .moveOutToHold
         | ⟨1, _⟩ => .inl .moveHoldToA
         | ⟨2, _⟩ => .inl .emitMTInput)
  | .inl .moveOutToHold =>
    pop (.inl .pOut) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pHold) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .moveOutToHold))
      (branch (fun v => v.1.1)
         (load (fun v => (v.1, .inl (1, none))) (goto fun _ => .inl .copyJMove))
         (load (fun v => (v.1, .inl (1, none))) (goto fun _ => .inl .pairCmp)))
  | .inl .moveHoldToA =>
    pop (.inl .pHold) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pA) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .moveHoldToA))
      (load (fun v => setScr MT v none) (goto fun _ => .inl .moveOutToB))
  | .inl .moveOutToB =>
    pop (.inl .pOut) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inl .pB) (fun _ => true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .moveOutToB))
      (load (fun v => (v.1, .inl (2, none))) (goto fun _ => .inl .pairCmp))
  | .inl .emitMTInput =>
    pop (.inl .pOut) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr MT.tm.k₀) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun v => setScr MT v none) (goto fun _ => .inl .emitMTInput))
      (load (fun v => (v.1, .inr MT.tm.initialState)) (goto fun _ => .inr MT.tm.main))
  | .inl .afterMT =>
    pop (.inr MT.tm.k₁) (fun v o => setScr MT v (o.map MT.outputAlphabet.toFun)) <|
    branch (fun v => v.1.1)
      (pop (.inl .inp) (fun v o =>
        let res := (rScr MT v).getD false
        let xb := o.getD false
        ((true, v.1.2 && (res == xb)), .inl (0, o))) <|
       push (.inl .xDone) (fun v => (rScr MT v).getD false) <|
       push (.inl .iCur) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none))) (goto fun _ => .inl .bitNextI))
      (branch (fun v => (rScr MT v).getD false)
         (push (.inl .cnStk) (fun _ => true) <|
          load (fun _ => ((false, false), .inl (0, none))) (goto fun _ => .inl .censusNext))
         (load (fun _ => ((false, false), .inl (0, none))) (goto fun _ => .inl .censusNext)))
  | .inl (.drainAll idx) =>
    pop (.inl (pkOfFin idx)) (fun v o => setScr MT v o) <|
    branch (fun v => (rScr MT v).isSome)
      (load (fun v => setScr MT v none) (goto fun _ => .inl (.drainAll idx)))
      (if h : idx.val < 12 then
         load (fun v => setScr MT v none) (goto fun _ => .inl (.drainAll ⟨idx.val + 1, by omega⟩))
       else
         push (.inl .out) (fun v => v.1.2) <|
         load (fun _ => ((false, false), .inl (0, none))) halt)
  | .inr l => liftMTStmt c MT (MT.tm.m l)

private def reconTM : FinTM2 where
  K := RK MT
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := RΓ MT
  Λ := RΛ c MT
  main := .inl .decodeX
  σ := Rσ MT
  initialState := ((false, false), .inl (0, none))
  m := reconProg c MT

private abbrev RCfg := TM2.Cfg (RΓ MT) (RΛ c MT) (Rσ MT)

private def mkRStk (st : PreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    ∀ k : RK MT, List (RΓ MT k)
  | .inl p => st.get p
  | .inr k => sm k

private abbrev empM : ∀ k : MT.tm.K, List (MT.tm.Γ k) := fun _ => []

private abbrev mkRCfg (l : Option (RΛ c MT)) (v : Rσ MT) (st : PreStks)
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) : RCfg c MT :=
  ⟨l, v, mkRStk MT st sm⟩

@[simp] private lemma mkRStk_inl (st : PreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) (p : PK) :
    mkRStk MT st sm (.inl p) = st.get p := rfl

@[simp] private lemma mkRStk_inr (st : PreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) (k : MT.tm.K) :
    mkRStk MT st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkRStk_inl {inst : DecidableEq (RK MT)}
    (st : PreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) (p : PK) (v : List Bool) :
    @Function.update (RK MT) (fun k => List (RΓ MT k)) inst (mkRStk MT st sm) (.inl p) v =
    mkRStk MT (st.set p v) sm := by
  funext k; rcases k with k | k
  · cases p <;> cases k <;> dsimp only [Function.update, mkRStk, PreStks.get, PreStks.set] <;>
      split_ifs with h <;> first | rfl | exact absurd rfl h | cases h
  · simp [Function.update, mkRStk]

@[simp] private lemma update_mkRStk_inr {inst : DecidableEq (RK MT)}
    (st : PreStks) (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k))
    (k : MT.tm.K) (v : List (MT.tm.Γ k)) :
    @Function.update (RK MT) (fun k => List (RΓ MT k)) inst (mkRStk MT st sm) (.inr k) v =
    mkRStk MT st (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq sm k v) := by
  funext j; rcases j with j | j
  · simp [Function.update, mkRStk]
  · dsimp only [Function.update, mkRStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]
    · have hne : (Sum.inr j : RK MT) ≠ Sum.inr k := by intro h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]

private def rStepIter (t : ℕ) (cfg : RCfg c MT) : Option (RCfg c MT) :=
  (fun o => Option.bind o (TM2.step (reconProg c MT)))^[t] (some cfg)

private lemma rStepIter_succ (t : ℕ) (cfg cfg' : RCfg c MT)
    (h : TM2.step (reconProg c MT) cfg = some cfg') :
    rStepIter c MT (t + 1) cfg = rStepIter c MT t cfg' := by
  simp only [rStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma rStepIter_add (t1 t2 : ℕ) (cfg cfg1 : RCfg c MT)
    (h : rStepIter c MT t1 cfg = some cfg1) :
    rStepIter c MT (t1 + t2) cfg = rStepIter c MT t2 cfg1 := by
  unfold rStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesR (k : PK) (n : ℕ)
    (q : TM2.Stmt (RΓ MT) (RΛ c MT) (Rσ MT))
    (v : Rσ MT) (st : PreStks) (sm : ∀ j : MT.tm.K, List (MT.tm.Γ j)) :
    TM2.stepAux (pushTruesR c MT k n q) v (mkRStk MT st sm) =
    TM2.stepAux q v (mkRStk MT (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp [pushTruesR, PreStks.set_get_self]
  | succ n ih =>
    simp only [pushTruesR, TM2.stepAux, mkRStk_inl, update_mkRStk_inl]
    rw [ih (st.set k (true :: st.get k))]
    rw [PreStks.get_set_self, PreStks.set_set_self, replicate_true_append_cons]

/- Lifting `MT.tm` execution -/

private def liftMTCfg (flags : Bool × Bool) (st : PreStks) (cfg : MT.tm.Cfg) : RCfg c MT :=
  match cfg.l with
  | some l => ⟨some (.inr l), (flags, .inr cfg.var), mkRStk MT st cfg.stk⟩
  | none => ⟨some (.inl .afterMT), (flags, .inl (0, none)), mkRStk MT st cfg.stk⟩

private lemma stepAux_liftMTStmt (flags : Bool × Bool) (st : PreStks)
    (q : TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ)
    (v : MT.tm.σ) (S : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    TM2.stepAux (liftMTStmt c MT q) (flags, .inr v) (mkRStk MT st S) =
    liftMTCfg c MT flags st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftMTStmt, TM2.stepAux, mkRStk_inr, update_mkRStk_inr]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftMTStmt, TM2.stepAux, mkRStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftMTStmt, TM2.stepAux, mkRStk_inr, update_mkRStk_inr]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (S k).tail =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftMTStmt, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftMTStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMTStmt, TM2.stepAux, liftMTCfg]
  | halt => simp [liftMTStmt, TM2.stepAux, liftMTCfg]

private lemma run_MT_iter (flags : Bool × Bool) (st : PreStks) (t : ℕ) (cfg cfg' : MT.tm.Cfg)
    (h : (fun o => Option.bind o MT.tm.step)^[t] (some cfg) = some cfg') :
    rStepIter c MT t (liftMTCfg c MT flags st cfg) = some (liftMTCfg c MT flags st cfg') := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    cases hst : MT.tm.step cfg with
    | none =>
      rw [hst] at h
      have hnone : ∀ r : ℕ, (fun o => Option.bind o MT.tm.step)^[r] none = none := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      rw [hnone] at h; cases h
    | some cfg1 =>
      rw [hst] at h
      rcases cfg with ⟨l, v, S⟩
      cases l with
      | none => simp [FinTM2.step, TM2.step] at hst
      | some l =>
        simp only [FinTM2.step, TM2.step] at hst
        injection hst with hst
        have hstep : TM2.step (reconProg c MT) (liftMTCfg c MT flags st ⟨some l, v, S⟩) =
            some (liftMTCfg c MT flags st cfg1) := by
          simp only [liftMTCfg, TM2.step, reconProg]
          rw [stepAux_liftMTStmt, hst]
          rfl
        rw [rStepIter_succ c MT t _ _ hstep]
        exact ih cfg1 h

/- Unary `Nat.pair` subroutine -/

private lemma run_sqCopy (flags : Bool × Bool) (ret : Fin 3) (st : PreStks)
    (b t1 out : ℕ) :
    rStepIter c MT (b + 1)
      (mkRCfg c MT (some (.inl .sqCopy)) (flags, .inl (ret, none))
        { st with
          pB := List.replicate b true, pT1 := List.replicate t1 true,
          pOut := List.replicate out true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .sqRest)) (flags, .inl (ret, none))
      { st with
        pB := [], pT1 := List.replicate (b + t1) true,
        pOut := List.replicate (b + out) true } (empM MT)) := by
  induction b generalizing t1 out with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ b ih =>
    rw [rStepIter_succ c MT (b + 1) _ (mkRCfg c MT (some (.inl .sqCopy)) (flags, .inl (ret, none))
        { st with
          pB := List.replicate b true, pT1 := List.replicate (t1 + 1) true,
          pOut := List.replicate (out + 1) true } (empM MT))]
    · rw [ih (t1 + 1) (out + 1)]
      congr 2; congr 1
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_sqRest (flags : Bool × Bool) (ret : Fin 3) (st : PreStks)
    (t1 b : ℕ) :
    rStepIter c MT (t1 + 1)
      (mkRCfg c MT (some (.inl .sqRest)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true, pT1 := List.replicate t1 true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
      { st with pB := List.replicate (t1 + b) true, pT1 := [] } (empM MT)) := by
  induction t1 generalizing b with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ t1 ih =>
    rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .sqRest)) (flags, .inl (ret, none))
        { st with pB := List.replicate (b + 1) true, pT1 := List.replicate t1 true } (empM MT))]
    · rw [ih (b + 1)]
      congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_sqOuter (flags : Bool × Bool) (ret : Fin 3) (st : PreStks)
    (a b out : ℕ) :
    rStepIter c MT (a * (2 * b + 3) + 1)
      (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate b true,
          pT1 := [], pOut := List.replicate out true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .sqDrainB)) (flags, .inl (ret, none))
      { st with
        pA := [], pB := List.replicate b true,
        pT1 := [], pOut := List.replicate (a * b + out) true } (empM MT)) := by
  induction a generalizing out with
  | zero =>
    simp only [Nat.zero_mul, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ a ih =>
    have hstep0 : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
          { st with
            pA := List.replicate (a + 1) true, pB := List.replicate b true,
            pT1 := [], pOut := List.replicate out true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .sqCopy)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate b true,
          pT1 := [], pOut := List.replicate out true } (empM MT)) := by
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]
    have hcopy := run_sqCopy c MT flags ret { st with pA := List.replicate a true } b 0 out
    simp only [List.replicate_zero, add_zero] at hcopy
    have hrest := run_sqRest c MT flags ret
      { st with pA := List.replicate a true, pOut := List.replicate (b + out) true } b 0
    simp only [List.replicate_zero, add_zero] at hrest
    have h1 : rStepIter c MT (b + 2)
        (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
          { st with
            pA := List.replicate (a + 1) true, pB := List.replicate b true,
            pT1 := [], pOut := List.replicate out true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .sqRest)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := [],
          pT1 := List.replicate b true, pOut := List.replicate (b + out) true } (empM MT)) := by
      rw [show b + 2 = (b + 1) + 1 from rfl, rStepIter_succ c MT (b + 1) _ _ hstep0]
      exact hcopy
    have h2 := rStepIter_add c MT (b + 2) (b + 1) _ _ h1
    rw [hrest] at h2
    have h3 := rStepIter_add c MT _ (a * (2 * b + 3) + 1) _ _ h2
    rw [ih (b + out)] at h3
    rw [show (a + 1) * (2 * b + 3) + 1 = b + 2 + (b + 1) + (a * (2 * b + 3) + 1) by ring]
    convert h3 using 4
    ring

private def pairRetLab (ret : Fin 3) : RLab c :=
  match ret with
  | ⟨0, _⟩ => .moveOutToHold
  | ⟨1, _⟩ => .moveHoldToA
  | ⟨2, _⟩ => .emitMTInput

private lemma run_sqDrainB (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (b : ℕ) :
    rStepIter c MT (b + 1)
      (mkRCfg c MT (some (.inl .sqDrainB)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true } (empM MT)) =
    some (mkRCfg c MT (some (.inl (pairRetLab c ret))) (flags, .inl (ret, none))
      { st with pB := [] } (empM MT)) := by
  induction b with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine rStepIter_succ c MT 0 _ _ ?_
    fin_cases ret <;>
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, pairRetLab]
  | succ b ih =>
    rw [rStepIter_succ c MT (b + 1) _ (mkRCfg c MT (some (.inl .sqDrainB)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true } (empM MT))]
    · exact ih
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairDrainB (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (b t2 : ℕ) :
    rStepIter c MT (b + 1)
      (mkRCfg c MT (some (.inl .pairDrainB)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true, pT2 := List.replicate t2 true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairMoveT1Out)) (flags, .inl (ret, none))
      { st with pB := [], pT2 := List.replicate (b + t2) true } (empM MT)) := by
  induction b generalizing t2 with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ b ih =>
    rw [rStepIter_succ c MT (b + 1) _ (mkRCfg c MT (some (.inl .pairDrainB)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true, pT2 := List.replicate (t2 + 1) true } (empM MT))]
    · rw [ih (t2 + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairMoveT1Out (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (t1 out : ℕ) :
    rStepIter c MT (t1 + 1)
      (mkRCfg c MT (some (.inl .pairMoveT1Out)) (flags, .inl (ret, none))
        { st with pT1 := List.replicate t1 true, pOut := List.replicate out true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairDupLt)) (flags, .inl (ret, none))
      { st with pT1 := [], pOut := List.replicate (t1 + out) true } (empM MT)) := by
  induction t1 generalizing out with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ t1 ih =>
    rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .pairMoveT1Out)) (flags, .inl (ret, none))
        { st with pT1 := List.replicate t1 true, pOut := List.replicate (out + 1) true } (empM MT))]
    · rw [ih (out + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairDupLt (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (t2 a b : ℕ) :
    rStepIter c MT (t2 + 1)
      (mkRCfg c MT (some (.inl .pairDupLt)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate b true,
          pT2 := List.replicate t2 true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
      { st with
        pA := List.replicate (t2 + a) true, pB := List.replicate (t2 + b) true,
        pT2 := [] } (empM MT)) := by
  induction t2 generalizing a b with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ t2 ih =>
    rw [rStepIter_succ c MT (t2 + 1) _ (mkRCfg c MT (some (.inl .pairDupLt)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate (a + 1) true, pB := List.replicate (b + 1) true,
          pT2 := List.replicate t2 true } (empM MT))]
    · rw [ih (a + 1) (b + 1)]
      congr 2; congr 1
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairDrainA (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (a t1 : ℕ) :
    rStepIter c MT (a + 1)
      (mkRCfg c MT (some (.inl .pairDrainA)) (flags, .inl (ret, none))
        { st with pA := List.replicate a true, pT1 := List.replicate t1 true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairMoveT2Out)) (flags, .inl (ret, none))
      { st with pA := [], pT1 := List.replicate (a + t1) true } (empM MT)) := by
  induction a generalizing t1 with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ a ih =>
    rw [rStepIter_succ c MT (a + 1) _ (mkRCfg c MT (some (.inl .pairDrainA)) (flags, .inl (ret, none))
        { st with pA := List.replicate a true, pT1 := List.replicate (t1 + 1) true } (empM MT))]
    · rw [ih (t1 + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairMoveT2Out (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (t2 out : ℕ) :
    rStepIter c MT (t2 + 1)
      (mkRCfg c MT (some (.inl .pairMoveT2Out)) (flags, .inl (ret, none))
        { st with pT2 := List.replicate t2 true, pOut := List.replicate out true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairDupGe)) (flags, .inl (ret, none))
      { st with pT2 := [], pOut := List.replicate (t2 + out) true } (empM MT)) := by
  induction t2 generalizing out with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ t2 ih =>
    rw [rStepIter_succ c MT (t2 + 1) _ (mkRCfg c MT (some (.inl .pairMoveT2Out)) (flags, .inl (ret, none))
        { st with pT2 := List.replicate t2 true, pOut := List.replicate (out + 1) true } (empM MT))]
    · rw [ih (out + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairDupGe (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (t1 a b out : ℕ) :
    rStepIter c MT (t1 + 1)
      (mkRCfg c MT (some (.inl .pairDupGe)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate b true,
          pT1 := List.replicate t1 true, pOut := List.replicate out true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .sqOuter)) (flags, .inl (ret, none))
      { st with
        pA := List.replicate (t1 + a) true, pB := List.replicate (t1 + b) true,
        pT1 := [], pOut := List.replicate (t1 + out) true } (empM MT)) := by
  induction t1 generalizing a b out with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ t1 ih =>
    rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .pairDupGe)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate (a + 1) true, pB := List.replicate (b + 1) true,
          pT1 := List.replicate t1 true, pOut := List.replicate (out + 1) true } (empM MT))]
    · rw [ih (a + 1) (b + 1) (out + 1)]
      congr 2; congr 1
      · congr 1; omega
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairCmp_lt (flags : Bool × Bool) (ret : Fin 3) (st : PreStks)
    (a d k : ℕ) :
    rStepIter c MT (a + 1)
      (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate (a + d + 1) true,
          pT1 := List.replicate k true, pT2 := List.replicate k true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairDrainB)) (flags, .inl (ret, none))
      { st with
        pA := [], pB := List.replicate (d + 1) true,
        pT1 := List.replicate (a + k) true, pT2 := List.replicate (a + k) true } (empM MT)) := by
  induction a generalizing k with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
      PreStks.get, PreStks.set, List.replicate_succ]
  | succ a ih =>
    have hrew : a + 1 + d + 1 = (a + d + 1) + 1 := by omega
    rw [hrew]
    rw [rStepIter_succ c MT (a + 1) _ (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate a true, pB := List.replicate (a + d + 1) true,
          pT1 := List.replicate (k + 1) true, pT2 := List.replicate (k + 1) true } (empM MT))]
    · rw [ih (k + 1)]
      congr 2; congr 1
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairCmp_ge (flags : Bool × Bool) (ret : Fin 3) (st : PreStks)
    (b d k : ℕ) :
    rStepIter c MT (b + 1)
      (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate (b + d) true, pB := List.replicate b true,
          pT1 := List.replicate k true, pT2 := List.replicate k true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairDrainA)) (flags, .inl (ret, none))
      { st with
        pA := List.replicate d true, pB := [],
        pT1 := List.replicate (b + k) true, pT2 := List.replicate (b + k) true } (empM MT)) := by
  induction b generalizing k with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ b ih =>
    have hrew : b + 1 + d = (b + d) + 1 := by omega
    rw [hrew]
    rw [rStepIter_succ c MT (b + 1) _ (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (ret, none))
        { st with
          pA := List.replicate (b + d) true, pB := List.replicate b true,
          pT1 := List.replicate (k + 1) true, pT2 := List.replicate (k + 1) true } (empM MT))]
    · rw [ih (k + 1)]
      congr 2; congr 1
      · congr 1; omega
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_pairSub (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (a b : ℕ) :
    ∃ t ≤ 2 * (a + b) ^ 2 + 8 * (a + b) + 10,
      rStepIter c MT t
        (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (ret, none))
          { st with
            pA := List.replicate a true, pB := List.replicate b true,
            pT1 := [], pT2 := [], pOut := [] } (empM MT)) =
      some (mkRCfg c MT (some (.inl (pairRetLab c ret))) (flags, .inl (ret, none))
        { st with
          pA := [], pB := [], pT1 := [], pT2 := [],
          pOut := List.replicate (Nat.pair a b) true } (empM MT)) := by
  by_cases hlt : a < b
  · set d := b - a - 1
    have hb : b = a + d + 1 := by omega
    have h1 := run_pairCmp_lt c MT flags ret { st with pOut := [] } a d 0
    simp only [List.replicate_zero, add_zero] at h1
    have h2 := run_pairDrainB c MT flags ret { st with pA := [], pT1 := List.replicate a true, pOut := [] } (d + 1) a
    have h3 := run_pairMoveT1Out c MT flags ret { st with pA := [], pB := [], pT2 := List.replicate (d + 1 + a) true } a 0
    simp only [List.replicate_zero, add_zero] at h3
    have h4 := run_pairDupLt c MT flags ret { st with pT1 := [], pOut := List.replicate a true } (d + 1 + a) 0 0
    simp only [List.replicate_zero, add_zero] at h4
    have h5 := run_sqOuter c MT flags ret { st with pT2 := [] } (d + 1 + a) (d + 1 + a) a
    have h6 := run_sqDrainB c MT flags ret { st with pA := [], pT1 := [], pT2 := [], pOut := List.replicate ((d + 1 + a) * (d + 1 + a) + a) true } (d + 1 + a)
    have s1 := rStepIter_add c MT (a + 1) (d + 1 + 1) _ _ h1; rw [h2] at s1
    have s2 := rStepIter_add c MT _ (a + 1) _ _ s1; rw [h3] at s2
    have s3 := rStepIter_add c MT _ (d + 1 + a + 1) _ _ s2; rw [h4] at s3
    have s4 := rStepIter_add c MT _ ((d + 1 + a) * (2 * (d + 1 + a) + 3) + 1) _ _ s3; rw [h5] at s4
    have s5 := rStepIter_add c MT _ (d + 1 + a + 1) _ _ s4; rw [h6] at s5
    have hpair : Nat.pair a b = (d + 1 + a) * (d + 1 + a) + a := by
      unfold Nat.pair; simp only [hlt, ↓reduceIte]
      have : d + 1 + a = b := by omega
      rw [this]
    refine ⟨(a + 1) + (d + 1 + 1) + (a + 1) + (d + 1 + a + 1) +
        ((d + 1 + a) * (2 * (d + 1 + a) + 3) + 1) + (d + 1 + a + 1), ?_, ?_⟩
    · have hbd : d + 1 + a = b := by omega
      rw [hbd]; nlinarith
    · conv_lhs => rw [hb]
      rw [← hpair] at s5
      exact s5
  · set d := a - b
    have ha : a = b + d := by omega
    have h1 := run_pairCmp_ge c MT flags ret { st with pOut := [] } b d 0
    simp only [List.replicate_zero, add_zero] at h1
    have h2 := run_pairDrainA c MT flags ret { st with pB := [], pT2 := List.replicate b true, pOut := [] } d b
    have h3 := run_pairMoveT2Out c MT flags ret { st with pA := [], pB := [], pT1 := List.replicate (d + b) true } b 0
    simp only [List.replicate_zero, add_zero] at h3
    have h4 := run_pairDupGe c MT flags ret { st with pT2 := [] } (d + b) 0 0 b
    simp only [List.replicate_zero, add_zero] at h4
    have h5 := run_sqOuter c MT flags ret { st with pT2 := [] } (d + b) (d + b) (d + b + b)
    have h6 := run_sqDrainB c MT flags ret { st with pA := [], pT1 := [], pT2 := [], pOut := List.replicate ((d + b) * (d + b) + (d + b + b)) true } (d + b)
    have s1 := rStepIter_add c MT (b + 1) (d + 1) _ _ h1; rw [h2] at s1
    have s2 := rStepIter_add c MT _ (b + 1) _ _ s1; rw [h3] at s2
    have s3 := rStepIter_add c MT _ (d + b + 1) _ _ s2; rw [h4] at s3
    have s4 := rStepIter_add c MT _ ((d + b) * (2 * (d + b) + 3) + 1) _ _ s3; rw [h5] at s4
    have s5 := rStepIter_add c MT _ (d + b + 1) _ _ s4; rw [h6] at s5
    have hpair : Nat.pair a b = (d + b) * (d + b) + (d + b + b) := by
      unfold Nat.pair; simp only [hlt, ↓reduceIte]
      have : d + b = a := by omega
      rw [this]; ring
    refine ⟨(b + 1) + (d + 1) + (b + 1) + (d + b + 1) +
        ((d + b) * (2 * (d + b) + 3) + 1) + (d + b + 1), ?_, ?_⟩
    · have hda : d + b = a := by omega
      rw [hda]; nlinarith
    · conv_lhs => rw [ha]
      rw [← hpair] at s5
      exact s5

/- Query preparation + single oracle call to `MT` -/

private lemma run_moveOutToHold (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (m h : ℕ) :
    rStepIter c MT (m + 1)
      (mkRCfg c MT (some (.inl .moveOutToHold)) (flags, .inl (ret, none))
        { st with pOut := List.replicate m true, pHold := List.replicate h true } (empM MT)) =
    some (mkRCfg c MT (some (.inl (if flags.1 then .copyJMove else .pairCmp))) (flags, .inl (1, none))
      { st with pOut := [], pHold := List.replicate (m + h) true } (empM MT)) := by
  induction m generalizing h with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    cases h1 : flags.1 <;>
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, h1]
  | succ m ih =>
    rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .moveOutToHold)) (flags, .inl (ret, none))
        { st with pOut := List.replicate m true, pHold := List.replicate (h + 1) true } (empM MT))]
    · rw [ih (h + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_moveHoldToA (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (h a : ℕ) :
    rStepIter c MT (h + 1)
      (mkRCfg c MT (some (.inl .moveHoldToA)) (flags, .inl (ret, none))
        { st with pA := List.replicate a true, pHold := List.replicate h true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .moveOutToB)) (flags, .inl (ret, none))
      { st with pA := List.replicate (h + a) true, pHold := [] } (empM MT)) := by
  induction h generalizing a with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ h ih =>
    rw [rStepIter_succ c MT (h + 1) _ (mkRCfg c MT (some (.inl .moveHoldToA)) (flags, .inl (ret, none))
        { st with pA := List.replicate (a + 1) true, pHold := List.replicate h true } (empM MT))]
    · rw [ih (a + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_moveOutToB (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (m b : ℕ) :
    rStepIter c MT (m + 1)
      (mkRCfg c MT (some (.inl .moveOutToB)) (flags, .inl (ret, none))
        { st with pB := List.replicate b true, pOut := List.replicate m true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (2, none))
      { st with pB := List.replicate (m + b) true, pOut := [] } (empM MT)) := by
  induction m generalizing b with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ m ih =>
    rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .moveOutToB)) (flags, .inl (ret, none))
        { st with pB := List.replicate (b + 1) true, pOut := List.replicate m true } (empM MT))]
    · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_emitMTInput (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (m k : ℕ) :
    rStepIter c MT (m + 1)
      (mkRCfg c MT (some (.inl .emitMTInput)) (flags, .inl (ret, none))
        { st with pOut := List.replicate m true }
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empM MT) MT.tm.k₀ (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate k true))))) =
    some (liftMTCfg c MT flags { st with pOut := [] }
      (initList MT.tm (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate (m + k) true))))) := by
  induction m generalizing k with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inl,
      PreStks.get, List.replicate_zero, List.head?_nil, Option.isSome_none, cond_false,
      update_mkRStk_inl, PreStks.set, List.tail_nil]
    congr 1; dsimp only [liftMTCfg, initList]; congr 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkRStk, Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
  | succ m ih =>
    rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .emitMTInput)) (flags, .inl (ret, none))
        { st with pOut := List.replicate m true }
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empM MT) MT.tm.k₀ (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate (k + 1) true)))))]
    · rw [ih (k + 1)]
      congr 2; congr 1; congr 1; congr 1; congr 1; omega
    · simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inl,
        PreStks.get, List.replicate_succ, List.head?_cons, Option.isSome_some, cond_true,
        update_mkRStk_inl, PreStks.set, List.tail_cons, mkRStk_inr, update_mkRStk_inr]
      congr 2
      funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkRStk]
        by_cases h : j = MT.tm.k₀
        · subst h
          simp only [Function.update, ↓reduceDIte, bitEncode_list_cons, List.map_cons]
        · simp only [Function.update, dif_neg h]

private lemma run_copyN (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (n : ℕ) :
    rStepIter c MT (2 * n + 2)
      (mkRCfg c MT (some (.inl .copyNMove)) (flags, .inl (ret, none))
        { st with nStk := List.replicate n true, pA := [], pT1 := [] } (empM MT)) =
    some (mkRCfg c MT (some (.inl .copySecondMove)) (flags, .inl (ret, none))
      { st with nStk := List.replicate n true, pA := List.replicate n true, pT1 := [] } (empM MT)) := by
  have hM : ∀ k a t1 : ℕ,
      rStepIter c MT (k + 1)
        (mkRCfg c MT (some (.inl .copyNMove)) (flags, .inl (ret, none))
          { st with
            nStk := List.replicate k true, pA := List.replicate a true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyNRest)) (flags, .inl (ret, none))
        { st with
          nStk := [], pA := List.replicate (k + a) true,
          pT1 := List.replicate (k + t1) true } (empM MT)) := by
    intro k; induction k with
    | zero =>
      intro a t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ k ih =>
      intro a t1
      rw [rStepIter_succ c MT (k + 1) _ (mkRCfg c MT (some (.inl .copyNMove)) (flags, .inl (ret, none))
          { st with
            nStk := List.replicate k true, pA := List.replicate (a + 1) true,
            pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (a + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hR : ∀ t1 k : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copyNRest)) (flags, .inl (ret, none))
          { st with
            nStk := List.replicate k true, pA := List.replicate n true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copySecondMove)) (flags, .inl (ret, none))
        { st with
          nStk := List.replicate (t1 + k) true, pA := List.replicate n true,
          pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro k; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro k
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copyNRest)) (flags, .inl (ret, none))
          { st with
            nStk := List.replicate (k + 1) true, pA := List.replicate n true,
            pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (k + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have s1 := hM n 0 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hR n 0; simp only [List.replicate_zero, add_zero] at s2
  have s := rStepIter_add c MT (n + 1) (n + 1) _ _ s1; rw [s2] at s
  rw [show 2 * n + 2 = n + 1 + (n + 1) by omega]; exact s

private lemma run_copySecond_false (mf : Bool) (ret : Fin 3) (st : PreStks) (k : ℕ) :
    rStepIter c MT (2 * k + 2)
      (mkRCfg c MT (some (.inl .copySecondMove)) ((false, mf), .inl (ret, none))
        { st with kCur := List.replicate k true, pB := [], pT1 := [] } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairCmp)) ((false, mf), .inl (0, none))
      { st with kCur := List.replicate k true, pB := List.replicate k true, pT1 := [] } (empM MT)) := by
  have hM : ∀ m b t1 : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl .copySecondMove)) ((false, mf), .inl (ret, none))
          { st with
            kCur := List.replicate m true, pB := List.replicate b true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copySecondRest)) ((false, mf), .inl (ret, none))
        { st with
          kCur := [], pB := List.replicate (m + b) true,
          pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro b t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro b t1
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .copySecondMove)) ((false, mf), .inl (ret, none))
          { st with
            kCur := List.replicate m true, pB := List.replicate (b + 1) true,
            pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (b + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hR : ∀ t1 m : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copySecondRest)) ((false, mf), .inl (ret, none))
          { st with
            kCur := List.replicate m true, pB := List.replicate k true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .pairCmp)) ((false, mf), .inl (0, none))
        { st with
          kCur := List.replicate (t1 + m) true, pB := List.replicate k true,
          pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copySecondRest)) ((false, mf), .inl (ret, none))
          { st with
            kCur := List.replicate (m + 1) true, pB := List.replicate k true,
            pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have s1 := hM k 0 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hR k 0; simp only [List.replicate_zero, add_zero] at s2
  have s := rStepIter_add c MT (k + 1) (k + 1) _ _ s1; rw [s2] at s
  rw [show 2 * k + 2 = k + 1 + (k + 1) by omega]; exact s

private lemma run_copySecond_true (mf : Bool) (ret : Fin 3) (st : PreStks) (cn : ℕ) :
    rStepIter c MT (2 * cn + 2)
      (mkRCfg c MT (some (.inl .copySecondMove)) ((true, mf), .inl (ret, none))
        { st with cnStk := List.replicate cn true, pB := [], pT1 := [] } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairCmp)) ((true, mf), .inl (0, none))
      { st with cnStk := List.replicate cn true, pB := List.replicate cn true, pT1 := [] } (empM MT)) := by
  have hM : ∀ m b t1 : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl .copySecondMove)) ((true, mf), .inl (ret, none))
          { st with
            cnStk := List.replicate m true, pB := List.replicate b true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copySecondRest)) ((true, mf), .inl (ret, none))
        { st with
          cnStk := [], pB := List.replicate (m + b) true,
          pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro b t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro b t1
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .copySecondMove)) ((true, mf), .inl (ret, none))
          { st with
            cnStk := List.replicate m true, pB := List.replicate (b + 1) true,
            pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (b + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hR : ∀ t1 m : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copySecondRest)) ((true, mf), .inl (ret, none))
          { st with
            cnStk := List.replicate m true, pB := List.replicate cn true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .pairCmp)) ((true, mf), .inl (0, none))
        { st with
          cnStk := List.replicate (t1 + m) true, pB := List.replicate cn true,
          pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copySecondRest)) ((true, mf), .inl (ret, none))
          { st with
            cnStk := List.replicate (m + 1) true, pB := List.replicate cn true,
            pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have s1 := hM cn 0 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hR cn 0; simp only [List.replicate_zero, add_zero] at s2
  have s := rStepIter_add c MT (cn + 1) (cn + 1) _ _ s1; rw [s2] at s
  rw [show 2 * cn + 2 = cn + 1 + (cn + 1) by omega]; exact s

private lemma run_copyJI (flags : Bool × Bool) (ret : Fin 3) (st : PreStks) (j i : ℕ) :
    rStepIter c MT (2 * j + 2 * i + 4)
      (mkRCfg c MT (some (.inl .copyJMove)) (flags, .inl (ret, none))
        { st with
          kCur := List.replicate j true, iCur := List.replicate i true,
          pA := [], pB := [], pT1 := [] } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (1, none))
      { st with
        kCur := List.replicate j true, iCur := List.replicate i true,
        pA := List.replicate j true, pB := List.replicate i true, pT1 := [] } (empM MT)) := by
  have hJM : ∀ m a t1 : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl .copyJMove)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate m true, iCur := List.replicate i true,
            pA := List.replicate a true, pB := [], pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyJRest)) (flags, .inl (ret, none))
        { st with
          kCur := [], iCur := List.replicate i true,
          pA := List.replicate (m + a) true, pB := [], pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro a t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro a t1
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .copyJMove)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate m true, iCur := List.replicate i true,
            pA := List.replicate (a + 1) true, pB := [], pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (a + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hJR : ∀ t1 m : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copyJRest)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate m true, iCur := List.replicate i true,
            pA := List.replicate j true, pB := [], pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyIMove)) (flags, .inl (ret, none))
        { st with
          kCur := List.replicate (t1 + m) true, iCur := List.replicate i true,
          pA := List.replicate j true, pB := [], pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copyJRest)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate (m + 1) true, iCur := List.replicate i true,
            pA := List.replicate j true, pB := [], pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hIM : ∀ m b t1 : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl .copyIMove)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate j true, iCur := List.replicate m true,
            pA := List.replicate j true, pB := List.replicate b true, pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyIRest)) (flags, .inl (ret, none))
        { st with
          kCur := List.replicate j true, iCur := [],
          pA := List.replicate j true, pB := List.replicate (m + b) true, pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro b t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro b t1
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .copyIMove)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate j true, iCur := List.replicate m true,
            pA := List.replicate j true, pB := List.replicate (b + 1) true, pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (b + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hIR : ∀ t1 m : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copyIRest)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate j true, iCur := List.replicate m true,
            pA := List.replicate j true, pB := List.replicate i true, pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (1, none))
        { st with
          kCur := List.replicate j true, iCur := List.replicate (t1 + m) true,
          pA := List.replicate j true, pB := List.replicate i true, pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copyIRest)) (flags, .inl (ret, none))
          { st with
            kCur := List.replicate j true, iCur := List.replicate (m + 1) true,
            pA := List.replicate j true, pB := List.replicate i true, pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have s1 := hJM j 0 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hJR j 0; simp only [List.replicate_zero, add_zero] at s2
  have s3 := hIM i 0 0; simp only [List.replicate_zero, add_zero] at s3
  have s4 := hIR i 0; simp only [List.replicate_zero, add_zero] at s4
  have a1 := rStepIter_add c MT (j + 1) (j + 1) _ _ s1; rw [s2] at a1
  have a2 := rStepIter_add c MT _ (i + 1) _ _ a1; rw [s3] at a2
  have a3 := rStepIter_add c MT _ (i + 1) _ _ a2; rw [s4] at a3
  rw [show 2 * j + 2 * i + 4 = j + 1 + (j + 1) + (i + 1) + (i + 1) by omega]; exact a3

/-- Unified oracle query lemma: from `copyNMove` through `pairSub` (3×) and `MT` to `afterMT`. -/
private lemma run_single_query (flags : Bool × Bool) (st : PreStks)
    (n secondVal rVal iVal M : ℕ)
    (hSecond : if flags.1 then st.cnStk = List.replicate secondVal true
               else st.kCur = List.replicate secondVal true)
    (hRI : flags.1 = true → st.kCur = List.replicate rVal true ∧ st.iCur = List.replicate iVal true)
    (hRI0 : flags.1 = false → rVal = 0 ∧ iVal = 0)
    (hn : st.nStk = List.replicate n true)
    (hWork : st.pA = [] ∧ st.pB = [] ∧ st.pT1 = [] ∧ st.pT2 = [] ∧ st.pOut = [] ∧ st.pHold = [])
    (hM : n ≤ M ∧ secondVal ≤ M ∧ rVal ≤ M ∧ iVal ≤ M) :
    let qcode := Nat.pair (Nat.pair n secondVal) (Nat.pair rVal iVal)
    let Qmax := (2 * (2 * M + 1) ^ 2 + 1) ^ 2
    ∃ t ≤ 10 * Qmax ^ 2 + 40 * Qmax + 50 + MT.time.eval (3 * Qmax),
      rStepIter c MT t (mkRCfg c MT (some (.inl .copyNMove)) (flags, .inl (0, none)) st (empM MT)) =
      some (mkRCfg c MT (some (.inl .afterMT)) (flags, .inl (0, none)) st
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empM MT) MT.tm.k₁ [MT.outputAlphabet.invFun (T (List.replicate qcode true))])) := by
  intro qcode Qmax
  rcases hWork with ⟨hpA, hpB, hpT1, hpT2, hpOut, hpHold⟩
  set p1 := Nat.pair n secondVal
  set p2 := Nat.pair rVal iVal
  have hp1_le : p1 ≤ (2 * M + 1) ^ 2 := nat_pair_mono_bound n secondVal M hM.1 hM.2.1
  have hp2_le : p2 ≤ (2 * M + 1) ^ 2 := nat_pair_mono_bound rVal iVal M hM.2.2.1 hM.2.2.2
  have hq_le : qcode ≤ Qmax := nat_pair_mono_bound p1 p2 ((2 * M + 1) ^ 2) hp1_le hp2_le
  have hM_le_Q : M ≤ Qmax := by
    have : M ≤ (2 * M + 1) ^ 2 := by nlinarith
    have : (2 * M + 1) ^ 2 ≤ Qmax := by dsimp only [Qmax]; nlinarith
    omega
  have hp1_le_Q : p1 ≤ Qmax := by
    have : (2 * M + 1) ^ 2 ≤ Qmax := by dsimp only [Qmax]; nlinarith
    omega
  have hp2_le_Q : p2 ≤ Qmax := by
    have : (2 * M + 1) ^ 2 ≤ Qmax := by dsimp only [Qmax]; nlinarith
    omega
  -- Normalize `st` with empty workspace
  have hst_n : { st with nStk := List.replicate n true, pA := [], pT1 := [] } = st := by
    cases st; simp_all
  -- Step 1: copyN
  have sN := run_copyN c MT flags 0 st n
  rw [hst_n] at sN
  -- Step 2: copySecond -> pairCmp (ret=0)
  have sSec : rStepIter c MT (2 * secondVal + 2)
      (mkRCfg c MT (some (.inl .copySecondMove)) (flags, .inl (0, none))
        { st with pA := List.replicate n true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .pairCmp)) (flags, .inl (0, none))
      { st with pA := List.replicate n true, pB := List.replicate secondVal true } (empM MT)) := by
    rcases flags with ⟨ph, mf⟩
    cases ph
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSecond
      have := run_copySecond_false c MT mf 0 { st with pA := List.replicate n true } secondVal
      have h1 : { { st with pA := List.replicate n true } with kCur := List.replicate secondVal true, pB := [], pT1 := [] } =
          { st with pA := List.replicate n true } := by cases st; simp_all
      have h2 : { { st with pA := List.replicate n true } with kCur := List.replicate secondVal true, pB := List.replicate secondVal true, pT1 := [] } =
          { st with pA := List.replicate n true, pB := List.replicate secondVal true } := by cases st; simp_all
      rwa [h1, h2] at this
    · simp only [↓reduceIte] at hSecond
      have := run_copySecond_true c MT mf 0 { st with pA := List.replicate n true } secondVal
      have h1 : { { st with pA := List.replicate n true } with cnStk := List.replicate secondVal true, pB := [], pT1 := [] } =
          { st with pA := List.replicate n true } := by cases st; simp_all
      have h2 : { { st with pA := List.replicate n true } with cnStk := List.replicate secondVal true, pB := List.replicate secondVal true, pT1 := [] } =
          { st with pA := List.replicate n true, pB := List.replicate secondVal true } := by cases st; simp_all
      rwa [h1, h2] at this
  -- Step 3: pairSub (n, secondVal) -> moveOutToHold
  obtain ⟨tp1, htp1, sp1⟩ := run_pairSub c MT flags 0 st n secondVal
  have hsp1_in : { st with
      pA := List.replicate n true, pB := List.replicate secondVal true,
      pT1 := [], pT2 := [], pOut := [] } =
      { st with pA := List.replicate n true, pB := List.replicate secondVal true } := by
    cases st; simp_all
  have hsp1_out : { st with
      pA := [], pB := [], pT1 := [], pT2 := [],
      pOut := List.replicate p1 true } =
      { st with pOut := List.replicate p1 true } := by
    cases st; simp_all
  rw [hsp1_in, hsp1_out] at sp1
  -- Step 4: moveOutToHold -> (copyJMove / pairCmp) -> pairSub (rVal, iVal) -> moveHoldToA
  have sHold := run_moveOutToHold c MT flags 0 st p1 0
  simp only [List.replicate_zero, add_zero] at sHold
  have hsh_in : { st with pOut := List.replicate p1 true, pHold := [] } =
      { st with pOut := List.replicate p1 true } := by cases st; simp_all
  have hsh_out : { st with pOut := [], pHold := List.replicate p1 true } =
      { st with pHold := List.replicate p1 true } := by cases st; simp_all
  rw [hsh_in, hsh_out] at sHold
  -- Step 4b: prepare (rVal, iVal) and compute pairSub
  have sP2 : ∃ t2 ≤ 2 * rVal + 2 * iVal + 4 + (2 * (rVal + iVal) ^ 2 + 8 * (rVal + iVal) + 10),
      rStepIter c MT t2
        (mkRCfg c MT (some (.inl (if flags.1 then .copyJMove else .pairCmp))) (flags, .inl (1, none))
          { st with pHold := List.replicate p1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .moveHoldToA)) (flags, .inl (1, none))
        { st with pOut := List.replicate p2 true, pHold := List.replicate p1 true } (empM MT)) := by
    obtain ⟨tp2, htp2, sp2⟩ := run_pairSub c MT flags 1 { st with pHold := List.replicate p1 true } rVal iVal
    have hsp2_out : { { st with pHold := List.replicate p1 true } with
        pA := [], pB := [], pT1 := [], pT2 := [], pOut := List.replicate p2 true } =
        { st with pOut := List.replicate p2 true, pHold := List.replicate p1 true } := by
      cases st; simp_all
    rw [hsp2_out] at sp2
    cases hfl : flags.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hr0, hi0⟩ := hRI0 hfl
      have hsp2_in : { { st with pHold := List.replicate p1 true } with
          pA := List.replicate rVal true, pB := List.replicate iVal true,
          pT1 := [], pT2 := [], pOut := [] } =
          { st with pHold := List.replicate p1 true } := by
        cases st; simp_all
      rw [hsp2_in] at sp2
      exact ⟨tp2, by omega, sp2⟩
    · simp only [↓reduceIte]
      have ⟨hk_r, hi_i⟩ := hRI hfl
      have sJI := run_copyJI c MT flags 1 { st with pHold := List.replicate p1 true } rVal iVal
      have hji_in : { { st with pHold := List.replicate p1 true } with
          kCur := List.replicate rVal true, iCur := List.replicate iVal true,
          pA := [], pB := [], pT1 := [] } =
          { st with pHold := List.replicate p1 true } := by
        cases st; simp_all
      have hji_out : { { st with pHold := List.replicate p1 true } with
          kCur := List.replicate rVal true, iCur := List.replicate iVal true,
          pA := List.replicate rVal true, pB := List.replicate iVal true, pT1 := [] } =
          { { st with pHold := List.replicate p1 true } with
            pA := List.replicate rVal true, pB := List.replicate iVal true,
            pT1 := [], pT2 := [], pOut := [] } := by
        cases st; simp_all
      rw [hji_in, hji_out] at sJI
      have stot := rStepIter_add c MT (2 * rVal + 2 * iVal + 4) tp2 _ _ sJI
      rw [sp2] at stot
      exact ⟨2 * rVal + 2 * iVal + 4 + tp2, by omega, stot⟩
  obtain ⟨t2, ht2, sp2Run⟩ := sP2
  -- Step 5: moveHoldToA, moveOutToB, pairSub (p1, p2) -> emitMTInput
  have sHA := run_moveHoldToA c MT flags 1 { st with pOut := List.replicate p2 true } p1 0
  simp only [List.replicate_zero, add_zero] at sHA
  have hha_in : { { st with pOut := List.replicate p2 true } with pA := [], pHold := List.replicate p1 true } =
      { st with pOut := List.replicate p2 true, pHold := List.replicate p1 true } := by cases st; simp_all
  have hha_out : { { st with pOut := List.replicate p2 true } with pA := List.replicate p1 true, pHold := [] } =
      { st with pA := List.replicate p1 true, pOut := List.replicate p2 true } := by cases st; simp_all
  rw [hha_in, hha_out] at sHA
  have sOB := run_moveOutToB c MT flags 1 { st with pA := List.replicate p1 true } p2 0
  simp only [List.replicate_zero, add_zero] at sOB
  have hob_in : { { st with pA := List.replicate p1 true } with pB := [], pOut := List.replicate p2 true } =
      { st with pA := List.replicate p1 true, pOut := List.replicate p2 true } := by cases st; simp_all
  have hob_out : { { st with pA := List.replicate p1 true } with pB := List.replicate p2 true, pOut := [] } =
      { st with pA := List.replicate p1 true, pB := List.replicate p2 true } := by cases st; simp_all
  rw [hob_in, hob_out] at sOB
  obtain ⟨tp3, htp3, sp3⟩ := run_pairSub c MT flags 2 st p1 p2
  have hsp3_in : { st with
      pA := List.replicate p1 true, pB := List.replicate p2 true,
      pT1 := [], pT2 := [], pOut := [] } =
      { st with pA := List.replicate p1 true, pB := List.replicate p2 true } := by cases st; simp_all
  have hsp3_out : { st with
      pA := [], pB := [], pT1 := [], pT2 := [],
      pOut := List.replicate qcode true } =
      { st with pOut := List.replicate qcode true } := by cases st; simp_all
  rw [hsp3_in, hsp3_out] at sp3
  -- Step 6: emitMTInput -> liftMTCfg (initList MT.tm ...)
  have sEmit := run_emitMTInput c MT flags 2 st qcode 0
  simp only [List.replicate_zero, add_zero, bitEncode_list_nil, List.map_nil] at sEmit
  have hemp_upd : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
      (empM MT) MT.tm.k₀ [] = empM MT := by
    funext k; dsimp only [Function.update, empM]; split_ifs with h
    · subst h; rfl
    · rfl
  have hst_pout : { st with pOut := [] } = st := by cases st; simp_all
  rw [hemp_upd, hst_pout] at sEmit
  -- Step 7: run MT.tm
  have hmt := MT.outputsFun (List.replicate qcode true)
  have hmtRun : rStepIter c MT hmt.steps
      (liftMTCfg c MT flags st (initList MT.tm (List.map MT.inputAlphabet.invFun (bitEncode (List.replicate qcode true))))) =
    some (liftMTCfg c MT flags st (haltList MT.tm (List.map MT.outputAlphabet.invFun (bitEncode (T (List.replicate qcode true)))))) :=
    run_MT_iter c MT flags st hmt.steps _ _ hmt.evals_in_steps
  have hlhalt : liftMTCfg c MT flags st (haltList MT.tm (List.map MT.outputAlphabet.invFun (bitEncode (T (List.replicate qcode true))))) =
      mkRCfg c MT (some (.inl .afterMT)) (flags, .inl (0, none)) st
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empM MT) MT.tm.k₁ [MT.outputAlphabet.invFun (T (List.replicate qcode true))]) := by
    dsimp only [liftMTCfg, haltList, mkRCfg, bitEncode_bool, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkRStk, Function.update, empM]; split_ifs with h
      · subst h; rfl
      · rfl
  rw [hlhalt] at hmtRun
  -- Stitch all steps together
  have hst_n' : { st with nStk := List.replicate n true, pA := List.replicate n true, pT1 := [] } =
      { st with pA := List.replicate n true } := by cases st; simp_all
  rw [hst_n'] at sN
  have c1 := rStepIter_add c MT (2 * n + 2) (2 * secondVal + 2) _ _ sN; rw [sSec] at c1
  have c2 := rStepIter_add c MT _ tp1 _ _ c1; rw [sp1] at c2; dsimp only [pairRetLab] at c2
  have c3 := rStepIter_add c MT _ (p1 + 1) _ _ c2; rw [sHold] at c3
  have c4 := rStepIter_add c MT _ t2 _ _ c3; rw [sp2Run] at c4
  have c5 := rStepIter_add c MT _ (p1 + 1) _ _ c4; rw [sHA] at c5
  have c6 := rStepIter_add c MT _ (p2 + 1) _ _ c5; rw [sOB] at c6
  have c7 := rStepIter_add c MT _ tp3 _ _ c6; rw [sp3] at c7; dsimp only [pairRetLab] at c7
  have c8 := rStepIter_add c MT _ (qcode + 1) _ _ c7; rw [sEmit] at c8
  have c9 := rStepIter_add c MT _ hmt.steps _ _ c8; rw [hmtRun] at c9
  refine ⟨_, ?_, c9⟩
  have hmt_le : hmt.steps ≤ MT.time.eval (3 * Qmax) := by
    have h1 : hmt.steps ≤ MT.time.eval (3 * qcode) := by
      have h0 := hmt.steps_le_m
      have hl : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (List.replicate qcode true)).length =
          3 * qcode := by
        change (bitEncode (List.replicate qcode true)).length = 3 * qcode
        rw [bitEncode_list_len, List.length_replicate]
      exact le_trans h0 (le_of_eq (congrArg MT.time.eval hl))
    exact h1.trans (eval_mono_nat MT.time (by omega))
  set B1 := 2 * M + 1
  set B2 := 2 * B1 ^ 2 + 1
  have hB1_le_B2 : B1 ≤ B2 := by
    have : B1 ≤ B1 ^ 2 := Nat.le_self_pow (by decide) B1
    omega
  have hB2_le_Q : B2 ≤ Qmax := Nat.le_self_pow (by decide) B2
  have h2M_le_B1 : 2 * M ≤ B1 := by omega
  have h2M_le_Q : 2 * M ≤ Qmax := h2M_le_B1.trans (hB1_le_B2.trans hB2_le_Q)
  have hp1_le_Q : p1 ≤ Qmax :=
    (nat_pair_mono_bound n secondVal M hM.1 hM.2.1).trans
      ((by omega : B1 ^ 2 ≤ B2).trans hB2_le_Q)
  have hp2_le_Q : p2 ≤ Qmax :=
    (nat_pair_mono_bound rVal iVal M hM.2.2.1 hM.2.2.2).trans
      ((by omega : B1 ^ 2 ≤ B2).trans hB2_le_Q)
  have hsq1 : (n + secondVal) ^ 2 ≤ Qmax :=
    (Nat.pow_le_pow_left (by omega : n + secondVal ≤ B1) 2).trans
      ((by omega : B1 ^ 2 ≤ B2).trans hB2_le_Q)
  have hsq2 : (rVal + iVal) ^ 2 ≤ Qmax :=
    (Nat.pow_le_pow_left (by omega : rVal + iVal ≤ B1) 2).trans
      ((by omega : B1 ^ 2 ≤ B2).trans hB2_le_Q)
  have hsq3 : (p1 + p2) ^ 2 ≤ Qmax :=
    Nat.pow_le_pow_left (by omega : p1 + p2 ≤ B2) 2
  have hp1p2_le_Q : p1 + p2 ≤ Qmax :=
    (by omega : p1 + p2 ≤ B2).trans hB2_le_Q
  omega

/- Drain all 13 stacks and halt with output `mf` -/

private lemma run_drainAll_step (flags : Bool × Bool) (idx : Fin 13) (st : PreStks) :
    rStepIter c MT ((st.get (pkOfFin idx)).length + 1)
      (mkRCfg c MT (some (.inl (.drainAll idx))) (flags, .inl (0, none)) st (empM MT)) =
    some (if h : idx.val < 12 then
        mkRCfg c MT (some (.inl (.drainAll ⟨idx.val + 1, by omega⟩))) (flags, .inl (0, none))
          (st.set (pkOfFin idx) []) (empM MT)
      else
        mkRCfg c MT none ((false, false), .inl (0, none))
          ((st.set (pkOfFin idx) []).set .out (flags.2 :: (st.set (pkOfFin idx) []).out)) (empM MT)) := by
  generalize hlen : (st.get (pkOfFin idx)).length = k
  induction k generalizing st with
  | zero =>
    have hnil : st.get (pkOfFin idx) = [] := List.eq_nil_of_length_eq_zero hlen
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inl, hnil,
      List.head?_nil, Option.isSome_none, cond_false, update_mkRStk_inl, List.tail_nil]
    split_ifs with hi
    · simp only [TM2.stepAux, mkRCfg]
    · simp only [TM2.stepAux, mkRCfg, mkRStk_inl, update_mkRStk_inl, PreStks.get]
  | succ k ih =>
    cases hs : st.get (pkOfFin idx) with
    | nil => simp [hs] at hlen
    | cons b t =>
      simp only [hs, List.length_cons, Nat.succ.injEq] at hlen
      rw [rStepIter_succ c MT (k + 1) _ (mkRCfg c MT (some (.inl (.drainAll idx))) (flags, .inl (0, none))
          (st.set (pkOfFin idx) t) (empM MT))]
      · have hih := ih (st.set (pkOfFin idx) t) (by rw [PreStks.get_set_self]; exact hlen)
        rw [hih, PreStks.set_set_self]
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, hs]

private lemma run_drainAll (flags : Bool × Bool) (st : PreStks) (hout : st.out = []) :
    rStepIter c MT (st.totalLen + 13)
      (mkRCfg c MT (some (.inl (.drainAll 0))) (flags, .inl (0, none)) st (empM MT)) =
    some (haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [flags.2])) := by
  have h0 := run_drainAll_step c MT flags 0 st
  have h1 := run_drainAll_step c MT flags 1 (st.set .inp [])
  have h2 := run_drainAll_step c MT flags 2 { st with inp := [], xDone := [] }
  have h3 := run_drainAll_step c MT flags 3 { st with inp := [], xDone := [], nStk := [] }
  have h4 := run_drainAll_step c MT flags 4 { st with inp := [], xDone := [], nStk := [], bRem := [] }
  have h5 := run_drainAll_step c MT flags 5 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [] }
  have h6 := run_drainAll_step c MT flags 6 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [] }
  have h7 := run_drainAll_step c MT flags 7 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [] }
  have h8 := run_drainAll_step c MT flags 8 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [], pA := [] }
  have h9 := run_drainAll_step c MT flags 9 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [], pA := [], pB := [] }
  have h10 := run_drainAll_step c MT flags 10 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [], pA := [], pB := [], pT1 := [] }
  have h11 := run_drainAll_step c MT flags 11 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [], pA := [], pB := [], pT1 := [], pT2 := [] }
  have h12 := run_drainAll_step c MT flags 12 { st with inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [], iCur := [], pA := [], pB := [], pT1 := [], pT2 := [], pOut := [] }
  simp only [pkOfFin, PreStks.get, PreStks.set, show (0 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(0 : Fin 13).val + 1, by omega⟩ : Fin 13) = 1 from rfl] at h0
  simp only [pkOfFin, PreStks.get, PreStks.set, show (1 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(1 : Fin 13).val + 1, by omega⟩ : Fin 13) = 2 from rfl] at h1
  simp only [pkOfFin, PreStks.get, PreStks.set, show (2 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(2 : Fin 13).val + 1, by omega⟩ : Fin 13) = 3 from rfl] at h2
  simp only [pkOfFin, PreStks.get, PreStks.set, show (3 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(3 : Fin 13).val + 1, by omega⟩ : Fin 13) = 4 from rfl] at h3
  simp only [pkOfFin, PreStks.get, PreStks.set, show (4 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(4 : Fin 13).val + 1, by omega⟩ : Fin 13) = 5 from rfl] at h4
  simp only [pkOfFin, PreStks.get, PreStks.set, show (5 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(5 : Fin 13).val + 1, by omega⟩ : Fin 13) = 6 from rfl] at h5
  simp only [pkOfFin, PreStks.get, PreStks.set, show (6 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(6 : Fin 13).val + 1, by omega⟩ : Fin 13) = 7 from rfl] at h6
  simp only [pkOfFin, PreStks.get, PreStks.set, show (7 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(7 : Fin 13).val + 1, by omega⟩ : Fin 13) = 8 from rfl] at h7
  simp only [pkOfFin, PreStks.get, PreStks.set, show (8 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(8 : Fin 13).val + 1, by omega⟩ : Fin 13) = 9 from rfl] at h8
  simp only [pkOfFin, PreStks.get, PreStks.set, show (9 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(9 : Fin 13).val + 1, by omega⟩ : Fin 13) = 10 from rfl] at h9
  simp only [pkOfFin, PreStks.get, PreStks.set, show (10 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(10 : Fin 13).val + 1, by omega⟩ : Fin 13) = 11 from rfl] at h10
  simp only [pkOfFin, PreStks.get, PreStks.set, show (11 : Fin 13).val < 12 by decide, ↓reduceDIte,
    show (⟨(11 : Fin 13).val + 1, by omega⟩ : Fin 13) = 12 from rfl] at h11
  simp only [pkOfFin, PreStks.get, PreStks.set, show ¬ (12 : Fin 13).val < 12 by decide, ↓reduceDIte] at h12
  have a1 := rStepIter_add c MT _ (st.xDone.length + 1) _ _ h0; rw [h1] at a1
  have a2 := rStepIter_add c MT _ (st.nStk.length + 1) _ _ a1; rw [h2] at a2
  have a3 := rStepIter_add c MT _ (st.bRem.length + 1) _ _ a2; rw [h3] at a3
  have a4 := rStepIter_add c MT _ (st.kCur.length + 1) _ _ a3; rw [h4] at a4
  have a5 := rStepIter_add c MT _ (st.cnStk.length + 1) _ _ a4; rw [h5] at a5
  have a6 := rStepIter_add c MT _ (st.iCur.length + 1) _ _ a5; rw [h6] at a6
  have a7 := rStepIter_add c MT _ (st.pA.length + 1) _ _ a6; rw [h7] at a7
  have a8 := rStepIter_add c MT _ (st.pB.length + 1) _ _ a7; rw [h8] at a8
  have a9 := rStepIter_add c MT _ (st.pT1.length + 1) _ _ a8; rw [h9] at a9
  have a10 := rStepIter_add c MT _ (st.pT2.length + 1) _ _ a9; rw [h10] at a10
  have a11 := rStepIter_add c MT _ (st.pOut.length + 1) _ _ a10; rw [h11] at a11
  have a12 := rStepIter_add c MT _ (st.pHold.length + 1) _ _ a11; rw [h12] at a12
  rw [hout] at a12
  have hhalt : mkRCfg c MT none ((false, false), .inl (0, none))
      { st with
        inp := [], xDone := [], nStk := [], bRem := [], kCur := [], cnStk := [],
        iCur := [], pA := [], pB := [], pT1 := [], pT2 := [], pOut := [], pHold := [],
        out := [flags.2] } (empM MT) =
      haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [flags.2]) := by
    dsimp only [mkRCfg, haltList, reconTM]
    congr 1; funext k; rcases k with k | k
    · cases k <;> simp [mkRStk, PreStks.get]
    · simp [mkRStk, empM]
  rw [hhalt] at a12
  rw [show st.totalLen + 13 = st.inp.length + 1 + (st.xDone.length + 1) + (st.nStk.length + 1) +
      (st.bRem.length + 1) + (st.kCur.length + 1) + (st.cnStk.length + 1) + (st.iCur.length + 1) +
      (st.pA.length + 1) + (st.pB.length + 1) + (st.pT1.length + 1) + (st.pT2.length + 1) +
      (st.pOut.length + 1) + (st.pHold.length + 1) by unfold PreStks.totalLen; omega]
  exact a12

/- Phase 2: Bit-reconstruction loop (`bitNextI`, `bitNextJ`) -/

private lemma run_drainI (flags : Bool × Bool) (st : PreStks) (i : ℕ) :
    rStepIter c MT (i + 1)
      (mkRCfg c MT (some (.inl .drainI)) (flags, .inl (0, none))
        { st with iCur := List.replicate i true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .restoreX)) (flags, .inl (0, none))
      { st with iCur := [] } (empM MT)) := by
  induction i with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ i ih =>
    rw [rStepIter_succ c MT (i + 1) _ (mkRCfg c MT (some (.inl .drainI)) (flags, .inl (0, none))
        { st with iCur := List.replicate i true } (empM MT))]
    · exact ih
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_restoreX (flags : Bool × Bool) (st : PreStks) (xd xr : List Bool) :
    rStepIter c MT (xd.length + 1)
      (mkRCfg c MT (some (.inl .restoreX)) (flags, .inl (0, none))
        { st with inp := xr, xDone := xd } (empM MT)) =
    some (mkRCfg c MT (some (.inl .bitNextJ)) (flags, .inl (0, none))
      { st with inp := xd.reverse ++ xr, xDone := [] } (empM MT)) := by
  induction xd generalizing xr with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [rStepIter_succ c MT (t.length + 1) _ (mkRCfg c MT (some (.inl .restoreX)) (flags, .inl (0, none))
        { st with inp := b :: xr, xDone := t } (empM MT))]
    · rw [ih (b :: xr)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]

private lemma run_bitNextI (x : List Bool) (jRem jCur cn M : ℕ)
    (hM : x.length ≤ M ∧ cn ≤ M ∧ jCur ≤ M) :
    let n := x.length
    let Qmax := (2 * (2 * M + 1) ^ 2 + 1) ^ 2
    let stepQ := 10 * Qmax ^ 2 + 40 * Qmax + 55 + MT.time.eval (3 * Qmax)
    ∀ (rem done : List Bool) (mf : Bool),
      done.reverse ++ rem = x →
      let allMatch := mf && decide (∀ r : Fin rem.length,
        T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair jCur (done.length + r.val))) true) = rem[r.val])
      ∃ t ≤ rem.length * stepQ + (if allMatch then 3 * n + jRem + jCur + cn + 20 else 2 * n + 4),
        rStepIter c MT t
          (mkRCfg c MT (some (.inl .bitNextI)) ((true, mf), .inl (0, none))
            { inp := rem, xDone := done, nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate jCur true,
              cnStk := List.replicate cn true, iCur := List.replicate done.length true } (empM MT)) =
        some (if allMatch then
            haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [true])
          else
            mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
              { inp := x, xDone := [], nStk := List.replicate n true,
                bRem := List.replicate jRem true, kCur := List.replicate jCur true,
                cnStk := List.replicate cn true, iCur := [] } (empM MT)) := by
  intro n Qmax stepQ rem
  induction rem with
  | nil =>
    intro done mf hcat
    have hdone_rev : done.reverse = x := by simpa using hcat
    have hdone_len : done.length = n := by rw [← List.length_reverse, hdone_rev]
    have hall : (mf && decide (∀ r : Fin ([] : List Bool).length,
        T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair jCur (done.length + r.val))) true) =
          ([] : List Bool)[r.val])) = mf := by
      simp
    dsimp only; rw [hall]
    cases mf with
    | true =>
      simp only [↓reduceIte]
      set st0 : PreStks :=
        { inp := [], xDone := done, nStk := List.replicate n true,
          bRem := List.replicate jRem true, kCur := List.replicate jCur true,
          cnStk := List.replicate cn true, iCur := List.replicate done.length true }
      have hstep0 : TM2.step (reconProg c MT)
          (mkRCfg c MT (some (.inl .bitNextI)) ((true, true), .inl (0, none)) st0 (empM MT)) =
        some (mkRCfg c MT (some (.inl (.drainAll 0))) ((true, true), .inl (0, none)) st0 (empM MT)) := by
        simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, st0]
      have hd := run_drainAll c MT (true, true) st0 rfl
      refine ⟨1 + st0.totalLen + 13, ?_, ?_⟩
      · simp only [st0, PreStks.totalLen, List.length_nil, List.length_replicate, hdone_len]; omega
      · rw [show 1 + st0.totalLen + 13 = (st0.totalLen + 13) + 1 by omega, rStepIter_succ c MT _ _ _ hstep0]
        exact hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep0 : TM2.step (reconProg c MT)
          (mkRCfg c MT (some (.inl .bitNextI)) ((true, false), .inl (0, none))
            { inp := [], xDone := done, nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate jCur true,
              cnStk := List.replicate cn true, iCur := List.replicate done.length true } (empM MT)) =
        some (mkRCfg c MT (some (.inl .drainI)) ((true, false), .inl (0, none))
          { inp := [], xDone := done, nStk := List.replicate n true,
            bRem := List.replicate jRem true, kCur := List.replicate jCur true,
            cnStk := List.replicate cn true, iCur := List.replicate done.length true } (empM MT)) := by
        simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get]
      have hdi := run_drainI c MT (true, false)
        { inp := [], xDone := done, nStk := List.replicate n true,
          bRem := List.replicate jRem true, kCur := List.replicate jCur true,
          cnStk := List.replicate cn true } done.length
      have hrx := run_restoreX c MT (true, false)
        { nStk := List.replicate n true, bRem := List.replicate jRem true,
          kCur := List.replicate jCur true, cnStk := List.replicate cn true, iCur := [] } done []
      simp only [List.append_nil, hdone_rev] at hrx
      have s1 := rStepIter_succ c MT (done.length + 1) _ _ hstep0
      rw [hdi] at s1
      have s2 := rStepIter_add c MT (done.length + 1 + 1) (done.length + 1) _ _ s1
      rw [hrx] at s2
      refine ⟨done.length + 1 + 1 + (done.length + 1), by omega, s2⟩
  | cons xb rem' ih =>
    intro done mf hcat
    have hdone_lt : done.length < n := by
      have : done.length + (xb :: rem').length = n := by
        rw [← List.length_reverse (as := done), ← List.length_append, hcat]
      simp at this; omega
    set st : PreStks :=
      { inp := xb :: rem', xDone := done, nStk := List.replicate n true,
        bRem := List.replicate jRem true, kCur := List.replicate jCur true,
        cnStk := List.replicate cn true, iCur := List.replicate done.length true }
    have hstep0 : TM2.step (reconProg c MT) (mkRCfg c MT (some (.inl .bitNextI)) ((true, mf), .inl (0, none)) st (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyNMove)) ((true, mf), .inl (0, none)) st (empM MT)) := by
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, st]
    obtain ⟨tq, htq, hqRun⟩ := run_single_query c MT (true, mf) st n cn jCur done.length M
      (by simp [st]) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hM.1, hM.2.1, hM.2.2, by omega⟩
    set res := T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair jCur done.length)) true)
    have hafter : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .afterMT)) ((true, mf), .inl (0, none)) st
          (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
            (empM MT) MT.tm.k₁ [MT.outputAlphabet.invFun res])) =
      some (mkRCfg c MT (some (.inl .bitNextI)) ((true, mf && (res == xb)), .inl (0, none))
        { inp := rem', xDone := xb :: done, nStk := List.replicate n true,
          bRem := List.replicate jRem true, kCur := List.replicate jCur true,
          cnStk := List.replicate cn true, iCur := List.replicate (xb :: done).length true } (empM MT)) := by
      simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inr,
        Function.update_self, List.head?_cons, Option.map_some, update_mkRStk_inr, List.tail_cons,
        mkRStk_inl, PreStks.get, st, Option.getD_some, update_mkRStk_inl,
        PreStks.set, List.length_cons, List.replicate_succ, cond_true]
      congr 1
      · congr 1
        · rw [MT.outputAlphabet.right_inv res]
        · funext j; rcases j with j | j
          · cases j <;> rfl
          · dsimp only [mkRStk]
            by_cases h : j = MT.tm.k₁
            · subst h; simp [Function.update_self, empM]
            · simp [Function.update_of_ne h, empM]
    have hcat' : (xb :: done).reverse ++ rem' = x := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hcat
    obtain ⟨trest, htrest, hrestRun⟩ := ih (xb :: done) (mf && (res == xb)) hcat'
    have hmatch_eq :
        ((mf && (res == xb)) && decide (∀ r : Fin rem'.length,
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair jCur ((xb :: done).length + r.val))) true) = rem'[r.val])) =
        (mf && decide (∀ r : Fin (xb :: rem').length,
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair jCur (done.length + r.val))) true) = (xb :: rem')[r.val])) := by
      rw [Bool.and_assoc]
      congr 1
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, htail⟩ ⟨r, hr⟩
        cases r with
        | zero => simpa only [add_zero, List.getElem_cons_zero] using h0
        | succ r =>
          have hr' : r < rem'.length := by simp at hr; omega
          have := htail ⟨r, hr'⟩
          simpa only [List.length_cons, show done.length + 1 + r = done.length + (r + 1) by omega,
            List.getElem_cons_succ] using this
      · intro hall
        refine ⟨?_, fun ⟨r, hr⟩ => ?_⟩
        · simpa only [add_zero, List.getElem_cons_zero] using hall ⟨0, by simp⟩
        · have := hall ⟨r + 1, by simp; omega⟩
          simpa only [List.length_cons, show done.length + 1 + r = done.length + (r + 1) by omega,
            List.getElem_cons_succ] using this
    have s1 := rStepIter_succ c MT tq _ _ hstep0
    rw [hqRun] at s1
    have s2 := rStepIter_add c MT (tq + 1) (trest + 1) _ _ s1
    rw [rStepIter_succ c MT trest _ _ hafter, hrestRun] at s2
    refine ⟨tq + 1 + (trest + 1), ?_, ?_⟩
    · rw [hmatch_eq] at htrest
      have htq' : tq ≤ 10 * Qmax ^ 2 + 40 * Qmax + 50 + MT.time.eval (3 * Qmax) := htq
      have hlen_mul : (xb :: rem').length * stepQ = rem'.length * stepQ + stepQ := by
        rw [List.length_cons]; ring
      omega
    · simpa only [hmatch_eq] using s2

private lemma run_bitNextJ (x : List Bool) (cn M : ℕ) (hM : x.length ≤ M ∧ cn ≤ M) :
    let n := x.length
    let Qmax := (2 * (2 * M + 1) ^ 2 + 1) ^ 2
    let stepQ := 10 * Qmax ^ 2 + 40 * Qmax + 55 + MT.time.eval (3 * Qmax)
    ∀ (jRem jCur : ℕ), jRem + jCur = cn →
      let found := decide (∃ r ∈ List.range jRem,
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + r + 1) i.val)) true))
      ∃ t ≤ jRem * (n * stepQ + 2 * n + 6) + 2 * n + 3 * cn + 25,
        rStepIter c MT t
          (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
            { inp := x, xDone := [], nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate jCur true,
              cnStk := List.replicate cn true, iCur := [] } (empM MT)) =
        some (haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [found])) := by
  intro n Qmax stepQ jRem
  induction jRem with
  | zero =>
    intro jCur hjcn
    have hfound : decide (∃ r ∈ List.range 0,
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + r + 1) i.val)) true)) = false := by
      simp
    dsimp only; rw [hfound]
    set st0 : PreStks :=
      { inp := x, xDone := [], nStk := List.replicate n true,
        bRem := [], kCur := List.replicate jCur true,
        cnStk := List.replicate cn true, iCur := [] }
    have hstep0 : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none)) st0 (empM MT)) =
      some (mkRCfg c MT (some (.inl (.drainAll 0))) ((true, false), .inl (0, none)) st0 (empM MT)) := by
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set, st0]
    have hd := run_drainAll c MT (true, false) st0 rfl
    refine ⟨1 + st0.totalLen + 13, ?_, ?_⟩
    · simp only [st0, PreStks.totalLen, List.length_nil, List.length_replicate]; omega
    · rw [List.replicate_zero, show 1 + st0.totalLen + 13 = (st0.totalLen + 13) + 1 by omega]
      rw [rStepIter_succ c MT (st0.totalLen + 13) _ _ hstep0]
      exact hd
  | succ jRem ih =>
    intro jCur hjcn
    have hstep0 : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
          { inp := x, xDone := [], nStk := List.replicate n true,
            bRem := List.replicate (jRem + 1) true, kCur := List.replicate jCur true,
            cnStk := List.replicate cn true, iCur := [] } (empM MT)) =
      some (mkRCfg c MT (some (.inl .bitNextI)) ((true, true), .inl (0, none))
        { inp := x, xDone := [], nStk := List.replicate n true,
          bRem := List.replicate jRem true, kCur := List.replicate (jCur + 1) true,
          cnStk := List.replicate cn true, iCur := [] } (empM MT)) := by
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]
    obtain ⟨ti, hti, hiRun⟩ := run_bitNextI c MT x jRem (jCur + 1) cn M ⟨hM.1, hM.2, by omega⟩ x [] true (by simp)
    simp only [List.length_nil, zero_add, List.replicate_zero, Bool.true_and] at hti hiRun
    have hcur_iff : (∀ r : Fin x.length,
        T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) r.val)) true) = x[r.val]) ↔
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) i.val)) true) := by
      constructor
      · intro hall
        refine List.ext_getElem (by simp [n]) fun i hi1 hi2 => ?_
        have hi_n : i < x.length := hi1
        simp only [List.getElem_ofFn]
        exact (hall ⟨i, hi_n⟩).symm
      · intro hxeq ⟨r, hr⟩
        have hget : x[r] = (List.ofFn fun i : Fin n =>
            T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) i.val)) true))[r]'(by simp [n]; exact hr) := by
          simp [hxeq]
        simpa only [List.getElem_ofFn] using hget.symm
    have hite_t : ∀ {α : Type} (a b : α), (if true = true then a else b) = a := fun _ _ => if_pos rfl
    have hite_f : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => if_neg (by decide)
    by_cases hhit : x = List.ofFn fun i : Fin n =>
        T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) i.val)) true)
    · have hcur_true : decide (∀ r : Fin x.length,
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) r.val)) true) = x[r.val]) = true :=
        decide_eq_true (hcur_iff.2 hhit)
      rw [hcur_true, hite_t] at hti
      rw [hcur_true] at hiRun
      have hiRun' : rStepIter c MT ti
          (mkRCfg c MT (some (.inl .bitNextI)) ((true, true), .inl (0, none))
            { inp := x, xDone := [], nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate (jCur + 1) true,
              cnStk := List.replicate cn true, iCur := [] } (empM MT)) =
          some (haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [true])) :=
        hiRun.trans (congrArg some (if_pos rfl))
      have hti' : ti ≤ n * stepQ + (3 * n + jRem + (jCur + 1) + cn + 20) := hti
      dsimp only
      rw [decide_eq_true (show ∃ r ∈ List.range (jRem + 1),
          x = List.ofFn fun i : Fin n =>
            T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + r + 1) i.val)) true)
          from ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hhit⟩)]
      refine ⟨ti + 1, ?_, ?_⟩
      · have hring : (jRem + 1) * (n * stepQ + 2 * n + 6) =
            jRem * (n * stepQ + 2 * n + 6) + (n * stepQ + 2 * n + 6) := by ring
        omega
      · rw [rStepIter_succ c MT ti _ _ hstep0]
        exact hiRun'
    · have hcur_false : decide (∀ r : Fin x.length,
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (jCur + 1) r.val)) true) = x[r.val]) = false :=
        decide_eq_false (mt hcur_iff.1 hhit)
      rw [hcur_false, hite_f] at hti
      rw [hcur_false] at hiRun
      have hiRun' : rStepIter c MT ti
          (mkRCfg c MT (some (.inl .bitNextI)) ((true, true), .inl (0, none))
            { inp := x, xDone := [], nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate (jCur + 1) true,
              cnStk := List.replicate cn true, iCur := [] } (empM MT)) =
          some (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
            { inp := x, xDone := [], nStk := List.replicate n true,
              bRem := List.replicate jRem true, kCur := List.replicate (jCur + 1) true,
              cnStk := List.replicate cn true, iCur := [] } (empM MT)) :=
        hiRun.trans (congrArg some (if_neg (by decide)))
      have hti' : ti ≤ n * stepQ + (2 * n + 4) := hti
      obtain ⟨trest, htrest, hrestRun⟩ := ih (jCur + 1) (by omega)
      have s1 := rStepIter_succ c MT ti _ _ hstep0
      rw [hiRun'] at s1
      have s2 := rStepIter_add c MT (ti + 1) trest _ _ s1
      rw [hrestRun] at s2
      refine ⟨ti + 1 + trest, ?_, ?_⟩
      · have hring : (jRem + 1) * (n * stepQ + 2 * n + 6) =
            jRem * (n * stepQ + 2 * n + 6) + (n * stepQ + 2 * n + 6) := by ring
        omega
      · refine s2.trans (congrArg (fun b : Bool =>
            some (haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun [b]))) ?_)
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨r, hr, hxeq⟩
          rw [List.mem_range] at hr
          refine ⟨r + 1, List.mem_range.mpr (by omega), ?_⟩
          simpa only [show jCur + (r + 1) + 1 = jCur + 1 + r + 1 by omega] using hxeq
        · rintro ⟨r, hr, hxeq⟩
          rw [List.mem_range] at hr
          cases r with
          | zero => exact absurd (by simpa using hxeq) hhit
          | succ r =>
            refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
            simpa only [show jCur + 1 + r + 1 = jCur + (r + 1) + 1 by omega] using hxeq

/- Phase 1: Census loop (`censusNext` -> `drainKCur` -> `copyCnMove` -> `bitNextJ`) -/

private lemma run_censusNext (x : List Bool) (B M : ℕ) (hM : x.length ≤ M ∧ B ≤ M) :
    let n := x.length
    let Qmax := (2 * (2 * M + 1) ^ 2 + 1) ^ 2
    let stepQ := 10 * Qmax ^ 2 + 40 * Qmax + 55 + MT.time.eval (3 * Qmax)
    ∀ (bRem kCur cnAcc : ℕ), bRem + kCur = B →
      let addCn := ((List.range bRem).filter fun r =>
        T (List.replicate (Nat.pair (Nat.pair n (kCur + r + 1)) (Nat.pair 0 0)) true)).length
      ∃ t ≤ bRem * stepQ + 1,
        rStepIter c MT t
          (mkRCfg c MT (some (.inl .censusNext)) ((false, false), .inl (0, none))
            { inp := x, nStk := List.replicate n true,
              bRem := List.replicate bRem true, kCur := List.replicate kCur true,
              cnStk := List.replicate cnAcc true } (empM MT)) =
        some (mkRCfg c MT (some (.inl .drainKCur)) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true,
            bRem := [], kCur := List.replicate B true,
            cnStk := List.replicate (cnAcc + addCn) true } (empM MT)) := by
  intro n Qmax stepQ bRem
  induction bRem with
  | zero =>
    intro kCur cnAcc hB
    have hkB : kCur = B := by omega
    subst hkB
    refine ⟨1, by omega, ?_⟩
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ bRem ih =>
    intro kCur cnAcc hB
    set st : PreStks :=
      { inp := x, nStk := List.replicate n true,
        bRem := List.replicate bRem true, kCur := List.replicate (kCur + 1) true,
        cnStk := List.replicate cnAcc true }
    have hstep0 : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .censusNext)) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true,
            bRem := List.replicate (bRem + 1) true, kCur := List.replicate kCur true,
            cnStk := List.replicate cnAcc true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyNMove)) ((false, false), .inl (0, none)) st (empM MT)) := by
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ, st]
    obtain ⟨tq, htq, hqRun⟩ := run_single_query c MT (false, false) st n (kCur + 1) 0 0 M
      (by simp [st]) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hM.1, by omega, Nat.zero_le _, Nat.zero_le _⟩
    set res := T (List.replicate (Nat.pair (Nat.pair n (kCur + 1)) (Nat.pair 0 0)) true)
    have hafter : TM2.step (reconProg c MT)
        (mkRCfg c MT (some (.inl .afterMT)) ((false, false), .inl (0, none)) st
          (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
            (empM MT) MT.tm.k₁ [MT.outputAlphabet.invFun res])) =
      some (mkRCfg c MT (some (.inl .censusNext)) ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate n true,
          bRem := List.replicate bRem true, kCur := List.replicate (kCur + 1) true,
          cnStk := List.replicate (cnAcc + cond res 1 0) true } (empM MT)) := by
      cases hres : res
      · simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inr,
          Function.update_self, List.head?_cons, Option.map_some, update_mkRStk_inr, List.tail_cons,
          Option.getD_some, MT.outputAlphabet.right_inv false, cond_false, add_zero]
        congr 2
        funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkRStk]
          by_cases h : j = MT.tm.k₁
          · subst h; simp [Function.update_self, empM]
          · simp [Function.update_of_ne h, empM]
      · simp only [TM2.step, reconProg, TM2.stepAux, rRet, rScr, setScr, mkRStk_inr,
          Function.update_self, List.head?_cons, Option.map_some, update_mkRStk_inr, List.tail_cons,
          Option.getD_some, MT.outputAlphabet.right_inv true, cond_false, cond_true, mkRStk_inl,
          PreStks.get, update_mkRStk_inl, PreStks.set, List.replicate_succ, st]
        congr 2
        funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkRStk]
          by_cases h : j = MT.tm.k₁
          · subst h; simp [Function.update_self, empM]
          · simp [Function.update_of_ne h, empM]
    obtain ⟨trest, htrest, hrestRun⟩ := ih (kCur + 1) (cnAcc + cond res 1 0) (by omega)
    have hfilt_len :
        ((List.range (bRem + 1)).filter fun r =>
          T (List.replicate (Nat.pair (Nat.pair n (kCur + r + 1)) (Nat.pair 0 0)) true)).length =
        cond res 1 0 + ((List.range bRem).filter fun r =>
          T (List.replicate (Nat.pair (Nat.pair n (kCur + 1 + r + 1)) (Nat.pair 0 0)) true)).length := by
      rw [List.range_succ_eq_map, List.filter_cons]
      have hmap : ((List.range bRem).map Nat.succ).filter
            (fun r => T (List.replicate (Nat.pair (Nat.pair n (kCur + r + 1)) (Nat.pair 0 0)) true)) =
          ((List.range bRem).filter fun r =>
            T (List.replicate (Nat.pair (Nat.pair n (kCur + 1 + r + 1)) (Nat.pair 0 0)) true)).map Nat.succ := by
        rw [List.filter_map]
        congr 1; congr 1; funext r
        simp only [Function.comp_apply, Nat.succ_eq_add_one,
          show kCur + (r + 1) + 1 = kCur + 1 + r + 1 by omega]
      rw [hmap]
      simp only [add_zero, show T (List.replicate (Nat.pair (Nat.pair n (kCur + 1)) (Nat.pair 0 0)) true) = res from rfl]
      cases res
      · simp [List.length_map]
      · simp [List.length_map]; omega
    have s1 := rStepIter_succ c MT tq _ _ hstep0
    rw [hqRun] at s1
    have s2 := rStepIter_add c MT (tq + 1) (trest + 1) _ _ s1
    rw [rStepIter_succ c MT trest _ _ hafter, hrestRun] at s2
    refine ⟨tq + 1 + (trest + 1), ?_, ?_⟩
    · have htq' : tq ≤ 10 * Qmax ^ 2 + 40 * Qmax + 50 + MT.time.eval (3 * Qmax) := htq
      have hring : (bRem + 1) * stepQ = bRem * stepQ + stepQ := by ring
      omega
    · rw [show cnAcc + cond res 1 0 + ((List.range bRem).filter fun r =>
          T (List.replicate (Nat.pair (Nat.pair n (kCur + 1 + r + 1)) (Nat.pair 0 0)) true)).length =
          cnAcc + ((List.range (bRem + 1)).filter fun r =>
          T (List.replicate (Nat.pair (Nat.pair n (kCur + r + 1)) (Nat.pair 0 0)) true)).length
        by rw [hfilt_len]; omega] at s2
      exact s2

private lemma run_drainKCur (st : PreStks) (k : ℕ) :
    rStepIter c MT (k + 1)
      (mkRCfg c MT (some (.inl .drainKCur)) ((false, false), .inl (0, none))
        { st with kCur := List.replicate k true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .copyCnMove)) ((false, false), .inl (0, none))
      { st with kCur := [] } (empM MT)) := by
  induction k with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
  | succ k ih =>
    rw [rStepIter_succ c MT (k + 1) _ (mkRCfg c MT (some (.inl .drainKCur)) ((false, false), .inl (0, none))
        { st with kCur := List.replicate k true } (empM MT))]
    · exact ih
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, List.replicate_succ]

private lemma run_copyCnToJ (st : PreStks) (cn : ℕ) :
    rStepIter c MT (2 * cn + 2)
      (mkRCfg c MT (some (.inl .copyCnMove)) ((false, false), .inl (0, none))
        { st with bRem := [], cnStk := List.replicate cn true, pT1 := [] } (empM MT)) =
    some (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
      { st with bRem := List.replicate cn true, cnStk := List.replicate cn true, pT1 := [] } (empM MT)) := by
  have hM : ∀ m b t1 : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl .copyCnMove)) ((false, false), .inl (0, none))
          { st with
            bRem := List.replicate b true, cnStk := List.replicate m true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .copyCnRest)) ((false, false), .inl (0, none))
        { st with
          bRem := List.replicate (m + b) true, cnStk := [],
          pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro b t1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro b t1
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl .copyCnMove)) ((false, false), .inl (0, none))
          { st with
            bRem := List.replicate (b + 1) true, cnStk := List.replicate m true,
            pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (b + 1) (t1 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hR : ∀ t1 m : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl .copyCnRest)) ((false, false), .inl (0, none))
          { st with
            bRem := List.replicate cn true, cnStk := List.replicate m true,
            pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl .bitNextJ)) ((true, false), .inl (0, none))
        { st with
          bRem := List.replicate cn true, cnStk := List.replicate (t1 + m) true,
          pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl .copyCnRest)) ((false, false), .inl (0, none))
          { st with
            bRem := List.replicate cn true, cnStk := List.replicate (m + 1) true,
            pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have s1 := hM cn 0 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hR cn 0; simp only [List.replicate_zero, add_zero] at s2
  have s := rStepIter_add c MT (cn + 1) (cn + 1) _ _ s1; rw [s2] at s
  rw [show 2 * cn + 2 = cn + 1 + (cn + 1) by omega]; exact s

/- Phase 0: Decode `bitEncode x` and compute `B = n ^ c + c` -/

private lemma run_powStage (x : List Bool) (idx : Fin c) (a : ℕ) :
    let n := x.length
    rStepIter c MT (a * (2 * n + 4) + 2)
      (mkRCfg c MT (some (.inl (.powMove idx))) ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate n true, bRem := List.replicate a true } (empM MT)) =
    some (mkRCfg c MT
      (some (.inl (if h : idx.val + 1 < c then .powMove ⟨idx.val + 1, h⟩ else .powAddC)))
      ((false, false), .inl (0, none))
      { inp := x, nStk := List.replicate n true, bRem := List.replicate (a * n) true } (empM MT)) := by
  intro n
  have hMove : ∀ k p : ℕ,
      rStepIter c MT (k + 1)
        (mkRCfg c MT (some (.inl (.powMove idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate k true,
            pA := List.replicate p true } (empM MT)) =
      some (mkRCfg c MT (some (.inl (.powOuter idx))) ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate n true, bRem := [],
          pA := List.replicate (k + p) true } (empM MT)) := by
    intro k; induction k with
    | zero =>
      intro p; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ k ih =>
      intro p
      rw [rStepIter_succ c MT (k + 1) _ (mkRCfg c MT (some (.inl (.powMove idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate k true,
            pA := List.replicate (p + 1) true } (empM MT))]
      · rw [ih (p + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hCopy : ∀ m b t1 p : ℕ,
      rStepIter c MT (m + 1)
        (mkRCfg c MT (some (.inl (.powCopy idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate m true, bRem := List.replicate b true,
            pA := List.replicate p true, pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl (.powRest idx))) ((false, false), .inl (0, none))
        { inp := x, nStk := [], bRem := List.replicate (m + b) true,
          pA := List.replicate p true, pT1 := List.replicate (m + t1) true } (empM MT)) := by
    intro m; induction m with
    | zero =>
      intro b t1 p; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ m ih =>
      intro b t1 p
      rw [rStepIter_succ c MT (m + 1) _ (mkRCfg c MT (some (.inl (.powCopy idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate m true, bRem := List.replicate (b + 1) true,
            pA := List.replicate p true, pT1 := List.replicate (t1 + 1) true } (empM MT))]
      · rw [ih (b + 1) (t1 + 1) p]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hRest : ∀ t1 m b p : ℕ,
      rStepIter c MT (t1 + 1)
        (mkRCfg c MT (some (.inl (.powRest idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate m true, bRem := List.replicate b true,
            pA := List.replicate p true, pT1 := List.replicate t1 true } (empM MT)) =
      some (mkRCfg c MT (some (.inl (.powOuter idx))) ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate (t1 + m) true, bRem := List.replicate b true,
          pA := List.replicate p true, pT1 := [] } (empM MT)) := by
    intro t1; induction t1 with
    | zero =>
      intro m b p; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]
    | succ t1 ih =>
      intro m b p
      rw [rStepIter_succ c MT (t1 + 1) _ (mkRCfg c MT (some (.inl (.powRest idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate (m + 1) true, bRem := List.replicate b true,
            pA := List.replicate p true, pT1 := List.replicate t1 true } (empM MT))]
      · rw [ih (m + 1) b p]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
  have hOuter : ∀ p b : ℕ,
      rStepIter c MT (p * (2 * n + 3) + 1)
        (mkRCfg c MT (some (.inl (.powOuter idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate b true,
            pA := List.replicate p true } (empM MT)) =
      some (mkRCfg c MT
        (some (.inl (if h : idx.val + 1 < c then .powMove ⟨idx.val + 1, h⟩ else .powAddC)))
        ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate n true, bRem := List.replicate (p * n + b) true } (empM MT)) := by
    intro p; induction p with
    | zero =>
      intro b; simp only [Nat.zero_mul, zero_add]
      refine rStepIter_succ c MT 0 _ _ ?_
      split_ifs with h <;>
        simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, h]
    | succ p ih =>
      intro b
      have hst0 : TM2.step (reconProg c MT)
          (mkRCfg c MT (some (.inl (.powOuter idx))) ((false, false), .inl (0, none))
            { inp := x, nStk := List.replicate n true, bRem := List.replicate b true,
              pA := List.replicate (p + 1) true } (empM MT)) =
        some (mkRCfg c MT (some (.inl (.powCopy idx))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate b true,
            pA := List.replicate p true } (empM MT)) := by
        simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
          PreStks.get, PreStks.set, List.replicate_succ]
      have sc := hCopy n b 0 p; simp only [List.replicate_zero, add_zero] at sc
      have sr := hRest n 0 (n + b) p; simp only [List.replicate_zero, add_zero] at sr
      have s1 := rStepIter_succ c MT (n + 1) _ _ hst0; rw [sc] at s1
      have s2 := rStepIter_add c MT (n + 2) (n + 1) _ _ s1; rw [sr] at s2
      have s3 := rStepIter_add c MT _ (p * (2 * n + 3) + 1) _ _ s2; rw [ih (n + b)] at s3
      rw [show (p + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (p * (2 * n + 3) + 1) by ring]
      convert s3 using 4; ring
  have s1 := hMove a 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hOuter a 0; simp only [List.replicate_zero, add_zero] at s2
  have s := rStepIter_add c MT (a + 1) (a * (2 * n + 3) + 1) _ _ s1; rw [s2] at s
  rw [show a * (2 * n + 4) + 2 = a + 1 + (a * (2 * n + 3) + 1) by ring]; exact s

private lemma run_powFrom (x : List Bool) :
    let n := x.length
    ∀ (rem : ℕ), rem ≤ c →
      let idx := c - rem
      ∃ t ≤ rem * ((n + 1) ^ c * (2 * n + 4) + 2) + 1,
        rStepIter c MT t
          (mkRCfg c MT
            (some (.inl (if h : idx < c then .powMove ⟨idx, h⟩ else .powAddC)))
            ((false, false), .inl (0, none))
            { inp := x, nStk := List.replicate n true, bRem := List.replicate (n ^ idx) true } (empM MT)) =
        some (mkRCfg c MT (some (.inl .censusNext)) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate (n ^ c + c) true } (empM MT)) := by
  intro n rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_mul, zero_add]
    refine ⟨1, le_refl 1, ?_⟩
    refine rStepIter_succ c MT 0 _ _ ?_
    simp only [TM2.step, reconProg]
    rw [stepAux_pushTruesR]
    simp only [TM2.stepAux, PreStks.get, PreStks.set, ← List.replicate_add]
    rw [Nat.add_comm c (n ^ c)]
  | succ rem ih =>
    intro hrem
    set idx := c - (rem + 1)
    have hlt : idx < c := by omega
    have hidx1 : idx + 1 = c - rem := by omega
    simp only [hlt, ↓reduceDIte]
    have hst := run_powStage c MT x ⟨idx, hlt⟩ (n ^ idx)
    dsimp only at hst
    have hpow : n ^ idx * n = n ^ (idx + 1) := (pow_succ n idx).symm
    rw [hpow] at hst
    have hpow_le : n ^ idx ≤ (n + 1) ^ c := by
      calc n ^ idx ≤ (n + 1) ^ idx := Nat.pow_le_pow_left (Nat.le_succ n) idx
        _ ≤ (n + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    obtain ⟨trest, htrest, hrestRun⟩ := ih (by omega)
    have hst' : rStepIter c MT (n ^ idx * (2 * n + 4) + 2)
        (mkRCfg c MT (some (.inl (.powMove ⟨idx, hlt⟩))) ((false, false), .inl (0, none))
          { inp := x, nStk := List.replicate n true, bRem := List.replicate (n ^ idx) true } (empM MT)) =
      some (mkRCfg c MT
        (some (.inl (if h : c - rem < c then .powMove ⟨c - rem, h⟩ else .powAddC)))
        ((false, false), .inl (0, none))
        { inp := x, nStk := List.replicate n true, bRem := List.replicate (n ^ (c - rem)) true } (empM MT)) := by
      simpa only [hidx1] using hst
    have s := rStepIter_add c MT _ trest _ _ hst'
    rw [hrestRun] at s
    refine ⟨n ^ idx * (2 * n + 4) + 2 + trest, ?_, s⟩
    have hm : n ^ idx * (2 * n + 4) ≤ (n + 1) ^ c * (2 * n + 4) := Nat.mul_le_mul_right _ hpow_le
    have hring : (rem + 1) * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 =
        rem * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 + ((n + 1) ^ c * (2 * n + 4) + 2) := by ring
    omega

private lemma run_decodeX (x xd : List Bool) (k : ℕ) :
    rStepIter c MT (x.length + 1)
      (mkRCfg c MT (some (.inl .decodeX)) ((false, false), .inl (0, none))
        { inp := bitEncode x, xDone := xd, nStk := List.replicate k true } (empM MT)) =
    some (mkRCfg c MT (some (.inl .revX)) ((false, false), .inl (0, none))
      { inp := [], xDone := x.reverse ++ xd, nStk := List.replicate (x.length + k) true } (empM MT)) := by
  induction x generalizing xd k with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine rStepIter_succ c MT 0 _ _ ?_
    simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
      PreStks.get, PreStks.set, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [rStepIter_succ c MT (t.length + 1) _ (mkRCfg c MT (some (.inl .decodeX)) ((false, false), .inl (0, none))
        { inp := bitEncode t, xDone := b :: xd, nStk := List.replicate (k + 1) true } (empM MT))]
    · rw [ih (b :: xd) (k + 1)]
      congr 2; congr 1
      · simp [List.reverse_cons, List.append_assoc]
      · congr 1; omega
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, bitEncode_list_cons, List.replicate_succ]

private lemma run_revX (xd xr : List Bool) (n : ℕ) :
    rStepIter c MT (xd.length + 1)
      (mkRCfg c MT (some (.inl .revX)) ((false, false), .inl (0, none))
        { inp := xr, xDone := xd, nStk := List.replicate n true } (empM MT)) =
    some (mkRCfg c MT
      (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
      ((false, false), .inl (0, none))
      { inp := xd.reverse ++ xr, xDone := [], nStk := List.replicate n true, bRem := [true] } (empM MT)) := by
  induction xd generalizing xr with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine rStepIter_succ c MT 0 _ _ ?_
    split_ifs with h <;>
      simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr,
        PreStks.get, PreStks.set, h]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [rStepIter_succ c MT (t.length + 1) _ (mkRCfg c MT (some (.inl .revX)) ((false, false), .inl (0, none))
        { inp := b :: xr, xDone := t, nStk := List.replicate n true } (empM MT))]
    · rw [ih (b :: xr)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, reconProg, TM2.stepAux, mkRCfg, rRet, rScr, setScr, PreStks.get, PreStks.set]

private lemma recon_initList (x : List Bool) :
    initList (reconTM c MT) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
    mkRCfg c MT (some (.inl .decodeX)) ((false, false), .inl (0, none))
      { inp := bitEncode x } (empM MT) := by
  dsimp only [initList, reconTM, mkRCfg]
  congr 1; funext k; rcases k with k | k
  · cases k <;> simp [mkRStk, PreStks.get]
  · simp [mkRStk, empM]

private noncomputable def reconTimePoly : Polynomial ℕ :=
  let Mpoly : Polynomial ℕ := Polynomial.X + Polynomial.X ^ c + Polynomial.C c
  let Qpoly : Polynomial ℕ := (Polynomial.C 2 * (Polynomial.C 2 * Mpoly + 1) ^ 2 + 1) ^ 2
  let stepQ : Polynomial ℕ :=
    Polynomial.C 10 * Qpoly ^ 2 + Polynomial.C 40 * Qpoly + Polynomial.C 55 +
      MT.time.comp (Polynomial.C 3 * Qpoly)
  Polynomial.C 10 * Polynomial.X +
  Polynomial.C c * ((Polynomial.X + 1) ^ c * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 2) +
  Mpoly * (Polynomial.X * stepQ + stepQ + Polynomial.C 2 * Polynomial.X + Polynomial.C 12) +
  Polynomial.C 40

private lemma recon_exists_steps (x : List Bool) :
    let target : List Bool → Bool := fun x =>
      let n := x.length
      let B := n ^ c + c
      let cn := ((List.range B).filter fun k =>
        T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
      decide (∃ j ∈ List.range cn,
        x = List.ofFn fun i : Fin n =>
          T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (j + 1) i.val)) true))
    ∃ t : ℕ,
      (fun o => Option.bind o (reconTM c MT).step)^[t]
        (some (initList (reconTM c MT) (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode x)))) =
      (Option.map (haltList (reconTM c MT)))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding Bool Bool).encode (target x)))) ∧
      t ≤ (reconTimePoly c MT).eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode x).length := by
  intro target
  set n := x.length
  set B := n ^ c + c
  set M := n + B
  set Qmax := (2 * (2 * M + 1) ^ 2 + 1) ^ 2
  set stepQ := 10 * Qmax ^ 2 + 40 * Qmax + 55 + MT.time.eval (3 * Qmax)
  set cn := ((List.range B).filter fun k =>
    T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
  have hcn_le_B : cn ≤ B := by
    calc cn ≤ (List.range B).length := List.length_filter_le _ _
      _ = B := List.length_range
  -- Phase 0: decodeX -> revX -> powFrom
  have hdec := run_decodeX c MT x [] 0
  simp only [List.append_nil, List.replicate_zero, add_zero] at hdec
  have hrev := run_revX c MT x.reverse [] n
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrev
  obtain ⟨tpow, htpow, hpowRun⟩ := run_powFrom c MT x c (le_refl c)
  simp only [Nat.sub_self, pow_zero] at hpowRun
  -- Phase 1: censusNext -> drainKCur -> copyCnToJ
  obtain ⟨tcen, htcen, hcenRun⟩ := run_censusNext c MT x B M ⟨by omega, by omega⟩ B 0 0 (by omega)
  simp only [List.replicate_zero, zero_add] at hcenRun
  have hdK := run_drainKCur c MT
    { inp := x, nStk := List.replicate n true, bRem := [], cnStk := List.replicate cn true } B
  have hcCn := run_copyCnToJ c MT
    { inp := x, nStk := List.replicate n true, kCur := [] } cn
  -- Phase 2: bitNextJ
  obtain ⟨tbit, htbit, hbitRun⟩ := run_bitNextJ c MT x cn M ⟨by omega, by omega⟩ cn 0 (by omega)
  simp only [List.replicate_zero, zero_add] at hbitRun
  -- Stitch all phases
  have s1 := rStepIter_add c MT (n + 1) (n + 1) _ _ hdec; rw [hrev] at s1
  have s2 := rStepIter_add c MT _ tpow _ _ s1
  have hpow_match : (mkRCfg c MT
      (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
      ((false, false), .inl (0, none))
      { inp := x, xDone := [], nStk := List.replicate n true, bRem := [true] } (empM MT)) =
      (mkRCfg c MT
      (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
      ((false, false), .inl (0, none))
      { inp := x, nStk := List.replicate n true, bRem := List.replicate 1 true } (empM MT)) := rfl
  rw [hpow_match, hpowRun] at s2
  have s3 := rStepIter_add c MT _ tcen _ _ s2; rw [hcenRun] at s3
  have s4 := rStepIter_add c MT _ (B + 1) _ _ s3; rw [hdK] at s4
  have s5 := rStepIter_add c MT _ (2 * cn + 2) _ _ s4; rw [hcCn] at s5
  have s6 := rStepIter_add c MT _ tbit _ _ s5; rw [hbitRun] at s6
  refine ⟨n + 1 + (n + 1) + tpow + tcen + (B + 1) + (2 * cn + 2) + tbit, ?_, ?_⟩
  · simp only [Option.map_some]
    change rStepIter c MT _ (initList (reconTM c MT) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (reconTM c MT) (List.map (Equiv.refl Bool).invFun (bitEncode (target x))))
    rw [recon_initList, bitEncode_bool]
    exact s6
  · have hlenx : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode x).length = 3 * n :=
      bitEncode_list_len x
    rw [hlenx]
    have hmono : (reconTimePoly c MT).eval n ≤ (reconTimePoly c MT).eval (3 * n) :=
      eval_mono_nat (reconTimePoly c MT) (by omega)
    have heval : (reconTimePoly c MT).eval n =
        10 * n + c * ((n + 1) ^ c * (2 * n + 4) + 2) +
        M * (n * stepQ + stepQ + 2 * n + 12) + 40 := by
      simp only [reconTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
      have hMeq : n + n ^ c + c = M := by dsimp only [M, B]; omega
      rw [hMeq]
    have htpow' : tpow ≤ c * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 := htpow
    have htcen' : tcen ≤ B * stepQ + 1 := htcen
    have htbit' : tbit ≤ cn * (n * stepQ + 2 * n + 6) + 2 * n + 3 * cn + 25 := htbit
    have hBM : B ≤ M := by omega
    have hcnM : cn ≤ M := by omega
    have h1 : B * stepQ ≤ M * stepQ := Nat.mul_le_mul_right _ hBM
    have h2 : cn * (n * stepQ + 2 * n + 6) ≤ M * (n * stepQ + 2 * n + 6) :=
      Nat.mul_le_mul_right _ hcnM
    have hring : M * (n * stepQ + stepQ + 2 * n + 12) =
        M * (n * stepQ + 2 * n + 6) + M * stepQ + 6 * M := by ring
    omega

private noncomputable def reconComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun x : List Bool =>
        let n := x.length
        let B := n ^ c + c
        let cn := ((List.range B).filter fun k =>
          T (List.replicate (Nat.pair (Nat.pair n (k + 1)) (Nat.pair 0 0)) true)).length
        decide (∃ j ∈ List.range cn,
          x = List.ofFn fun i : Fin n =>
            T (List.replicate (Nat.pair (Nat.pair n cn) (Nat.pair (j + 1) i.val)) true))) where
  tm := reconTM c MT
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := reconTimePoly c MT
  outputsFun x :=
    { steps := (recon_exists_steps c MT x).choose
      evals_in_steps := (recon_exists_steps c MT x).choose_spec.1
      steps_le_m := (recon_exists_steps c MT x).choose_spec.2 }

end ReconMachine

end OMA.PneNPR16H3R1H4R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1.H2 := by
  rintro c T ⟨MT⟩
  exact ⟨OMA.PneNPR16H3R1H4R1H2.reconComputable c MT⟩
