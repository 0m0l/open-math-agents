import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R12

-- Step ComplexityTheory.NP_ne_coNP.R12.H3: Lautemann Pi-verifier is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPnecoNPR12H3

private def ofBits (l : List Bool) : ℕ :=
  l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0

private lemma testBit_ofBits (l : List Bool) :
    ∀ i : ℕ, (ofBits l).testBit i = l[i]?.getD false := by
  induction l with
  | nil => intro i; simp [ofBits]
  | cons b bs ih =>
    intro i
    cases i with
    | zero =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_zero, List.getElem?_cons_zero, Option.getD]
      cases b <;> simp
    | succ i =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_succ, List.getElem?_cons_succ]
      change ((b.toNat + 2 * ofBits bs) / 2).testBit i = bs[i]?.getD false
      have hdiv : (b.toNat + 2 * ofBits bs) / 2 = ofBits bs := by
        cases b <;> simp [Bool.toNat] <;> omega
      rw [hdiv]
      exact ih i

private def xorPad : ℕ → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | m + 1, a, b => xor (a.head?.getD false) (b.head?.getD false) :: xorPad m a.tail b.tail

private lemma len_xorPad (m : ℕ) (a b : List Bool) : (xorPad m a b).length = m := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih => simp [xorPad, ih]

private lemma getElem?_tail (l : List Bool) (i : ℕ) : l.tail[i]? = l[i + 1]? := by
  cases l with
  | nil => simp
  | cons _ _ => rfl

private lemma map_range_testBit_eq_xorPad (y S : List Bool) (m j : ℕ) :
    (List.range m).map (fun i =>
      ((ofBits (y.take m) ^^^ (ofBits S / (2 ^ m) ^ j % 2 ^ m)).testBit i)) =
      xorPad m (y.take m) (S.drop (j * m)) := by
  have hgen : ∀ (k : ℕ) (a b : List Bool),
      (List.range k).map (fun i => xor (a[i]?.getD false) (b[i]?.getD false)) = xorPad k a b := by
    intro k
    induction k with
    | zero => intro a b; rfl
    | succ k ih =>
      intro a b
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, xorPad]
      congr 1
      · cases a <;> cases b <;> rfl
      · rw [← ih a.tail b.tail]
        apply List.map_congr_left
        intro i _
        simp [Function.comp_def, getElem?_tail]
  rw [← hgen m (y.take m) (S.drop (j * m))]
  apply List.map_congr_left
  intro i hi
  have him : i < m := List.mem_range.mp hi
  rw [Nat.testBit_xor, testBit_ofBits, Nat.testBit_mod_two_pow, decide_eq_true him, Bool.true_and,
    ← pow_mul, Nat.mul_comm m j, Nat.testBit_div_two_pow, testBit_ofBits]
  simp [List.getElem?_drop, Nat.add_comm]

private def dPref : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: dPref xs

private lemma dPref_append (a b : List Bool) : dPref (a ++ b) = dPref a ++ dPref b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [dPref, ih]

private lemma delimit_append (a b : List Bool) : delimit (a ++ b) = dPref a ++ delimit b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [delimit, dPref, ih]

private lemma bitEncode_append (a b : List Bool) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change true :: c :: false :: bitEncode (cs ++ b) =
      true :: c :: false :: (bitEncode cs ++ bitEncode b)
    rw [ih]

private lemma len_dPref (l : List Bool) : (dPref l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [dPref, ih]; omega

private lemma len_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit, ih]; omega

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp [ih]; omega

private inductive Aux
  | inp | xCopy | xTmp | sRem | yBuf | yLen | zBuf | zTmp
  | nStk | mSave | qSave | jRem | bud | tmp | nTmp | acc
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .xCopy, .xTmp, .sRem, .yBuf, .yLen, .zBuf, .zTmp,
    .nStk, .mSave, .qSave, .jRem, .bud, .tmp, .nTmp, .acc},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p q : Polynomial ℕ)
  | px | ps | revS | py | revY
  | hAddP (j : Fin (p.natDegree + 1))
  | hMulMoveP (j : Fin p.natDegree)
  | hMulOuterP (j : Fin p.natDegree)
  | hMulCopyP (j : Fin p.natDegree)
  | hMulRestP (j : Fin p.natDegree)
  | saveM
  | hAddQ (j : Fin (q.natDegree + 1))
  | hMulMoveQ (j : Fin q.natDegree)
  | hMulOuterQ (j : Fin q.natDegree)
  | hMulCopyQ (j : Fin q.natDegree)
  | hMulRestQ (j : Fin q.natDegree)
  | drainN | saveQ | addM | restM0 | mulOuter | mulCopy | mulRest | restJ0
  | cmpLen | drainYLen | takeZ | restM1 | revZ
  | jLoop | copyX1 | copyX2 | zip | copyW | restM2 | restQ2 | restZ | mvM | afterM
  | dStart (res : Bool)
  | dInp | dX | dS | dY | dYL | dZ | dN | dM | dQ | dJ | dB | dOut
  deriving DecidableEq

private def phEquiv (p q : Polynomial ℕ) :
    Ph p q ≃ Fin 43 ⊕
      (Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree)) ⊕
      (Fin (q.natDegree + 1) ⊕ (Fin 4 × Fin q.natDegree)) where
  toFun
    | .px => .inl 0
    | .ps => .inl 1
    | .revS => .inl 2
    | .py => .inl 3
    | .revY => .inl 4
    | .saveM => .inl 5
    | .drainN => .inl 6
    | .saveQ => .inl 7
    | .addM => .inl 8
    | .restM0 => .inl 9
    | .mulOuter => .inl 10
    | .mulCopy => .inl 11
    | .mulRest => .inl 12
    | .restJ0 => .inl 13
    | .cmpLen => .inl 14
    | .drainYLen => .inl 15
    | .takeZ => .inl 16
    | .restM1 => .inl 17
    | .revZ => .inl 18
    | .jLoop => .inl 19
    | .copyX1 => .inl 20
    | .copyX2 => .inl 21
    | .zip => .inl 22
    | .copyW => .inl 23
    | .restM2 => .inl 24
    | .restQ2 => .inl 25
    | .restZ => .inl 26
    | .mvM => .inl 27
    | .afterM => .inl 28
    | .dStart false => .inl 29
    | .dStart true => .inl 30
    | .dInp => .inl 31
    | .dX => .inl 32
    | .dS => .inl 33
    | .dY => .inl 34
    | .dYL => .inl 35
    | .dZ => .inl 36
    | .dN => .inl 37
    | .dM => .inl 38
    | .dQ => .inl 39
    | .dJ => .inl 40
    | .dB => .inl 41
    | .dOut => .inl 42
    | .hAddP j => .inr (.inl (.inl j))
    | .hMulMoveP j => .inr (.inl (.inr (0, j)))
    | .hMulOuterP j => .inr (.inl (.inr (1, j)))
    | .hMulCopyP j => .inr (.inl (.inr (2, j)))
    | .hMulRestP j => .inr (.inl (.inr (3, j)))
    | .hAddQ j => .inr (.inr (.inl j))
    | .hMulMoveQ j => .inr (.inr (.inr (0, j)))
    | .hMulOuterQ j => .inr (.inr (.inr (1, j)))
    | .hMulCopyQ j => .inr (.inr (.inr (2, j)))
    | .hMulRestQ j => .inr (.inr (.inr (3, j)))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .ps
    | .inl ⟨2, _⟩ => .revS
    | .inl ⟨3, _⟩ => .py
    | .inl ⟨4, _⟩ => .revY
    | .inl ⟨5, _⟩ => .saveM
    | .inl ⟨6, _⟩ => .drainN
    | .inl ⟨7, _⟩ => .saveQ
    | .inl ⟨8, _⟩ => .addM
    | .inl ⟨9, _⟩ => .restM0
    | .inl ⟨10, _⟩ => .mulOuter
    | .inl ⟨11, _⟩ => .mulCopy
    | .inl ⟨12, _⟩ => .mulRest
    | .inl ⟨13, _⟩ => .restJ0
    | .inl ⟨14, _⟩ => .cmpLen
    | .inl ⟨15, _⟩ => .drainYLen
    | .inl ⟨16, _⟩ => .takeZ
    | .inl ⟨17, _⟩ => .restM1
    | .inl ⟨18, _⟩ => .revZ
    | .inl ⟨19, _⟩ => .jLoop
    | .inl ⟨20, _⟩ => .copyX1
    | .inl ⟨21, _⟩ => .copyX2
    | .inl ⟨22, _⟩ => .zip
    | .inl ⟨23, _⟩ => .copyW
    | .inl ⟨24, _⟩ => .restM2
    | .inl ⟨25, _⟩ => .restQ2
    | .inl ⟨26, _⟩ => .restZ
    | .inl ⟨27, _⟩ => .mvM
    | .inl ⟨28, _⟩ => .afterM
    | .inl ⟨29, _⟩ => .dStart false
    | .inl ⟨30, _⟩ => .dStart true
    | .inl ⟨31, _⟩ => .dInp
    | .inl ⟨32, _⟩ => .dX
    | .inl ⟨33, _⟩ => .dS
    | .inl ⟨34, _⟩ => .dY
    | .inl ⟨35, _⟩ => .dYL
    | .inl ⟨36, _⟩ => .dZ
    | .inl ⟨37, _⟩ => .dN
    | .inl ⟨38, _⟩ => .dM
    | .inl ⟨39, _⟩ => .dQ
    | .inl ⟨40, _⟩ => .dJ
    | .inl ⟨41, _⟩ => .dB
    | .inl ⟨42, _⟩ => .dOut
    | .inl ⟨_ + 43, h⟩ => absurd h (by omega)
    | .inr (.inl (.inl j)) => .hAddP j
    | .inr (.inl (.inr (⟨0, _⟩, j))) => .hMulMoveP j
    | .inr (.inl (.inr (⟨1, _⟩, j))) => .hMulOuterP j
    | .inr (.inl (.inr (⟨2, _⟩, j))) => .hMulCopyP j
    | .inr (.inl (.inr (⟨3, _⟩, j))) => .hMulRestP j
    | .inr (.inl (.inr (⟨_ + 4, h⟩, _))) => absurd h (by omega)
    | .inr (.inr (.inl j)) => .hAddQ j
    | .inr (.inr (.inr (⟨0, _⟩, j))) => .hMulMoveQ j
    | .inr (.inr (.inr (⟨1, _⟩, j))) => .hMulOuterQ j
    | .inr (.inr (.inr (⟨2, _⟩, j))) => .hMulCopyQ j
    | .inr (.inr (.inr (⟨3, _⟩, j))) => .hMulRestQ j
    | .inr (.inr (.inr (⟨_ + 4, h⟩, _))) => absurd h (by omega)
  left_inv := by
    intro x
    cases x with
    | dStart b => cases b <;> rfl
    | _ => rfl
  right_inv := by
    rintro (i | (j | ⟨i, j⟩) | (j | ⟨i, j⟩))
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (p q : Polynomial ℕ) : Fintype (Ph p q) :=
  Fintype.ofEquiv _ (phEquiv p q).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) (p q : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M p q s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M p q s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M p q s₁) (lS M p q s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .afterM

private def pushMany (M : FinTM2) (p q : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool × Option Bool)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushMany M p q k n s)

private def prg (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool) :
    M.Λ ⊕ Ph p q →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool × Option Bool)
  | .inl l => lS M p q (M.m l)
  | .inr .px =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2.1 == some true)
           (.pop (.inl .inp) (fun v o => (v.1, o, none)) <|
            .branch (fun v => v.2.1 == some true)
              (.pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => false) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun v => v.2.1.getD false) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => false) <|
               .push (.inl .nStk) (fun _ => true) <|
               .load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .px)
              (.load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr (.dStart false)))
           (.push (.inl .xCopy) (fun _ => true) <|
            .push (.inl .xCopy) (fun _ => true) <|
            .push (.inl .xCopy) (fun _ => true) <|
            .push (.inl .xCopy) (fun _ => false) <|
            .push (.inl .xCopy) (fun _ => true) <|
            .push (.inl .xCopy) (fun _ => false) <|
            .load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .ps))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.dStart false))
  | .inr .ps =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .tmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .ps)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revS)
  | .inr .revS =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .sRem) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revS)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .py)
  | .inr .py =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .tmp) (fun v => v.2.1.getD false) <|
         .push (.inl .yLen) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .py)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revY)
  | .inr .revY =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .yBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revY)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAddP ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAddP j) =>
    pushMany M p q .bud (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        .goto fun _ => .inr (.hMulMoveP ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .saveM
  | .inr (.hMulMoveP j) =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulMoveP j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuterP j))
  | .inr (.hMulOuterP j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopyP j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAddP ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopyP j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopyP j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRestP j))
  | .inr (.hMulRestP j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRestP j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuterP j))
  | .inr .saveM =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .push (.inl .jRem) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .saveM)
        (.push (.inl .jRem) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAddQ ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAddQ j) =>
    pushMany M p q .bud (q.coeff (q.natDegree - j.val)) <|
      if h : j.val < q.natDegree then
        .goto fun _ => .inr (.hMulMoveQ ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainN
  | .inr (.hMulMoveQ j) =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulMoveQ j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuterQ j))
  | .inr (.hMulOuterQ j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopyQ j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAddQ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopyQ j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopyQ j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRestQ j))
  | .inr (.hMulRestQ j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRestQ j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuterQ j))
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainN)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .saveQ)
  | .inr .saveQ =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .qSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .saveQ)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .addM)
  | .inr .addM =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .addM)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM0)
  | .inr .restM0 =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM0)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulOuter)
  | .inr .mulOuter =>
    .pop (.inl .jRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulCopy)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restJ0)
  | .inr .mulCopy =>
    .pop (.inl .qSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulCopy)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulRest)
  | .inr .mulRest =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .qSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulRest)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mulOuter)
  | .inr .restJ0 =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .jRem) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restJ0)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .cmpLen)
  | .inr .cmpLen =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.pop (.inl .yLen) (fun v o => (v.1, o, none)) <|
         .branch (fun v => v.2.1.isSome)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cmpLen)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dStart inv)))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainYLen)
  | .inr .drainYLen =>
    .pop (.inl .yLen) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainYLen)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .takeZ)
  | .inr .takeZ =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .pop (.inl .yBuf) (fun v o => (v.1, o, none)) <|
         .push (.inl .zTmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .takeZ)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM1)
  | .inr .restM1 =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM1)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revZ)
  | .inr .revZ =>
    .pop (.inl .zTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .zBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revZ)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .jLoop)
  | .inr .jLoop =>
    .pop (.inl .jRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .copyX1)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dStart (!inv)))
  | .inr .copyX1 =>
    .pop (.inl .xCopy) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .xTmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyX1)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyX2)
  | .inr .copyX2 =>
    .pop (.inl .xTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .xCopy) (fun v => v.2.1.getD false) <|
         .push (.inl .acc) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyX2)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .zip)
  | .inr .zip =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .pop (.inl .zBuf) (fun v o => (v.1, o, none)) <|
         .pop (.inl .sRem) (fun v o => (v.1, v.2.1, o)) <|
         .push (.inl .zTmp) (fun v => v.2.1.getD false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => xor (v.2.1.getD false) (v.2.2.getD false)) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .zip)
        (.push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyW)
  | .inr .copyW =>
    .pop (.inl .qSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .nTmp) (fun _ => true) <|
         .pop (.inl .yBuf) (fun v o => (v.1, o, none)) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.1.getD false) <|
         .push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyW)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM2)
  | .inr .restM2 =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM2)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restQ2)
  | .inr .restQ2 =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .qSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restQ2)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restZ)
  | .inr .restZ =>
    .pop (.inl .zTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .zBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restZ)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mvM)
  | .inr .mvM =>
    .pop (.inl .acc) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.1.getD false)) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mvM)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inl M.main)
  | .inr .afterM =>
    .pop (.inr M.k₁) (fun v o => (M.initialState, o.map eOut, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .jLoop)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dStart inv))
  | .inr (.dStart res) =>
    .push (.inl .acc) (fun _ => res) <|
      .load (fun v => (v.1, none, none)) <|
      .goto fun _ => .inr .dInp
  | .inr .dInp =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dX)
  | .inr .dX =>
    .pop (.inl .xCopy) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dX)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dS)
  | .inr .dS =>
    .pop (.inl .sRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dS)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dY)
  | .inr .dY =>
    .pop (.inl .yBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dY)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dYL)
  | .inr .dYL =>
    .pop (.inl .yLen) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dYL)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dZ)
  | .inr .dZ =>
    .pop (.inl .zBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dZ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dN)
  | .inr .dN =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dN)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dM)
  | .inr .dM =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dM)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dQ)
  | .inr .dQ =>
    .pop (.inl .qSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dQ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dJ)
  | .inr .dJ =>
    .pop (.inl .jRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dJ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dB)
  | .inr .dB =>
    .pop (.inl .bud) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dB)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dOut)
  | .inr .dOut =>
    .pop (.inl .acc) (fun v o => (v.1, o, none)) <|
      .push (.inr M.k₁) (fun v => eOut.symm (v.2.1.getD false)) <|
      .load (fun v => (v.1, none, none)) <|
      .halt

private def N (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph p q
    main := .inr .px
    σ := M.σ × Option Bool × Option Bool
    initialState := (M.initialState, none, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p q eIn eOut inv }

private def mk (M : FinTM2)
    (i xc xt srem yb yl zb zt n ms qs jr b t nt a : List Bool)
    (ms' : ∀ k : M.K, List (M.Γ k)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .xCopy => xc
  | .inl .xTmp => xt
  | .inl .sRem => srem
  | .inl .yBuf => yb
  | .inl .yLen => yl
  | .inl .zBuf => zb
  | .inl .zTmp => zt
  | .inl .nStk => n
  | .inl .mSave => ms
  | .inl .qSave => qs
  | .inl .jRem => jr
  | .inl .bud => b
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inl .acc => a
  | .inr k => ms' k

private def lC (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb ms qs jr : List Bool) (c : M.Cfg) : (N M p q eIn eOut inv).Cfg where
  l := match c.l with | none => some (.inr .afterM) | some l => some (.inl l)
  var := (c.var, none, none)
  stk := mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] c.stk

private lemma stepAux_lS (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb ms qs jr : List Bool) (s : TM2.Stmt M.Γ M.Λ M.σ)
    (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (lS M p q s) (v, none, none)
        (mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] S) =
      lC M p q eIn eOut inv xc srem yb zb ms qs jr (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] S)
        (.inr k) (f v :: S k) =
        mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] (update S k (f v :: S k)) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases h : x = k
        · subst h; simp [mk, update]
        · simp [mk, update, h]
    rw [hstk]; exact ih v (update S k (f v :: S k))
  | peek k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] S)
        (.inr k) (S k).tail =
        mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] (update S k (S k).tail) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases h : x = k
        · subst h; simp [mk, update]
        · simp [mk, update, h]
    rw [hstk]; exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih => dsimp only [lS, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    dsimp only [lS, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma iter_lC_active (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb ms qs jr : List Bool) :
    ∀ (t : ℕ) (c c' : M.Cfg),
      (flip bind M.step)^[t] (some c) = some c' →
      (flip bind (N M p q eIn eOut inv).step)^[t]
        (some (lC M p q eIn eOut inv xc srem yb zb ms qs jr c)) =
        some (lC M p q eIn eOut inv xc srem yb zb ms qs jr c') := by
  intro t
  induction t with
  | zero => intro c c' h; cases h; rfl
  | succ t ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_ | l, var, stk⟩
    · simp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step] at h
      have hnone : ∀ n : ℕ, (flip bind M.step)^[n] none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      erw [hnone] at h; cases h
    · have hstep : flip bind M.step (some ⟨some l, var, stk⟩) = some (TM2.stepAux (M.m l) var stk) := rfl
      have hstepN : flip bind (N M p q eIn eOut inv).step
          (some (lC M p q eIn eOut inv xc srem yb zb ms qs jr ⟨some l, var, stk⟩)) =
          some (lC M p q eIn eOut inv xc srem yb zb ms qs jr (TM2.stepAux (M.m l) var stk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M p q eIn eOut inv xc srem yb zb ms qs jr (M.m l) var stk)
      rw [hstep] at h
      rw [hstepN]
      exact ih _ _ h

private lemma stepAux_pushMany (M : FinTM2) (p q : Polynomial ℕ)
    (i xc xt srem yb yl zb zt n ms qs jr b t nt a : List Bool)
    (ms' : ∀ k : M.K, List (M.Γ k)) (v : M.σ × Option Bool × Option Bool)
    (c : ℕ) (s : TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool × Option Bool)) :
    TM2.stepAux (pushMany M p q .bud c s) v
        (mk M i xc xt srem yb yl zb zt n ms qs jr b t nt a ms') =
      TM2.stepAux s v
        (mk M i xc xt srem yb yl zb zt n ms qs jr (List.replicate c true ++ b) t nt a ms') := by
  induction c generalizing b with
  | zero => rfl
  | succ c ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hstk : update (mk M i xc xt srem yb yl zb zt n ms qs jr b t nt a ms')
        (.inl .bud) (true :: b) =
        mk M i xc xt srem yb yl zb zt n ms qs jr (true :: b) t nt a ms' := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [hstk, ih (true :: b)]
    congr 1
    funext x
    rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma undelimit_cases (u : List Bool) :
    (∃ x S, u = delimit x ++ S ∧ undelimit u = some (x, S)) ∨
    (undelimit u = none ∧ ∃ x, u = dPref x ∨ u = dPref x ++ [true]) := by
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases u with
    | nil => exact Or.inr ⟨rfl, [], Or.inl rfl⟩
    | cons b₁ r₁ =>
      cases b₁ with
      | false => exact Or.inl ⟨[], r₁, rfl, rfl⟩
      | true =>
        cases r₁ with
        | nil => exact Or.inr ⟨rfl, [], Or.inr rfl⟩
        | cons b₂ r₂ =>
          have hlt : r₂.length < n := by simp at hlen; omega
          rcases ih r₂.length hlt r₂ rfl with ⟨x, S, rfl, hu⟩ | ⟨hu, x, rfl | rfl⟩
          · refine Or.inl ⟨b₂ :: x, S, rfl, ?_⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: x, Or.inl rfl⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: x, Or.inr rfl⟩
            simp [undelimit, hu]

private lemma run_px_dPref (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (x rest xc : List Bool) (n : ℕ) :
    (flip bind (N M p q eIn eOut inv).step)^[x.length]
      (some { l := some (.inr .px), var := (M.initialState, none, none),
              stk := mk M (dPref (bitEncode (dPref x)) ++ rest) xc [] [] [] [] [] []
                (List.replicate n true) [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .px), var := (M.initialState, none, none),
             stk := mk M rest ((dPref (bitEncode (dPref x))).reverse ++ xc) [] [] [] [] [] []
               (List.replicate (n + x.length) true) [] [] [] [] [] [] [] (fun _ => []) } := by
  induction x generalizing xc n with
  | nil => simp [dPref]; rfl
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hpref : dPref (bitEncode (dPref (b :: xs))) ++ rest =
        true :: true :: true :: true :: true :: false ::
        true :: true :: true :: b :: true :: false ::
        (dPref (bitEncode (dPref xs)) ++ rest) := rfl
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .px), var := (M.initialState, none, none),
                stk := mk M (dPref (bitEncode (dPref (b :: xs))) ++ rest) xc [] [] [] [] [] []
                  (List.replicate n true) [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none, none),
               stk := mk M (dPref (bitEncode (dPref xs)) ++ rest)
                 (false :: true :: b :: true :: true :: true ::
                  false :: true :: true :: true :: true :: true :: xc)
                 [] [] [] [] [] [] (List.replicate (n + 1) true) [] [] [] [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih _ (n + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (dPref (bitEncode (dPref (b :: xs)))).reverse =
          (dPref (bitEncode (dPref xs))).reverse ++
          [false, true, b, true, true, true, false, true, true, true, true, true] := by
        change (true :: true :: true :: true :: true :: false ::
          true :: true :: true :: b :: true :: false ::
          dPref (bitEncode (dPref xs))).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl
    · simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_px_ok (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (x S y : List Bool) :
    (flip bind (N M p q eIn eOut inv).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none, none),
              stk := mk M (bitEncode (delimit x ++ S, y)) [] [] [] [] [] [] []
                [] [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .ps), var := (M.initialState, none, none),
             stk := mk M (delimit (bitEncode S) ++ bitEncode y)
               (dPref (bitEncode (delimit x))).reverse [] [] [] [] [] []
               (List.replicate x.length true) [] [] [] [] [] [] [] (fun _ => []) } := by
  have henc : bitEncode (delimit x ++ S, y) =
      dPref (bitEncode (dPref x)) ++
      (true :: true :: true :: false :: true :: false :: (delimit (bitEncode S) ++ bitEncode y)) := by
    change delimit (bitEncode (delimit x ++ S)) ++ bitEncode y = _
    have hdx : delimit x = dPref x ++ [false] := by
      rw [← List.append_nil x, delimit_append]; simp [delimit]
    rw [bitEncode_append, delimit_append, hdx, bitEncode_append, dPref_append,
      List.append_assoc, List.append_assoc]
    rfl
  rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
  have h0 := run_px_dPref M p q eIn eOut inv x
    (true :: true :: true :: false :: true :: false :: (delimit (bitEncode S) ++ bitEncode y)) [] 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
  rw [h0]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
    mk, List.head?, List.tail, Option.getD, beq_self_eq_true, Bool.false_eq_true, cond_true,
    cond_false]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
  all_goals simp [mk, update]
  have hrev : (dPref (bitEncode (delimit x))).reverse =
      false :: true :: false :: true :: true :: true :: (dPref (bitEncode (dPref x))).reverse := by
    have hd : delimit x = dPref x ++ [false] := by
      rw [← List.append_nil x, delimit_append]; simp [delimit]
    rw [hd, bitEncode_append, dPref_append, List.reverse_append]; rfl
  rw [hrev]

private lemma run_px_none (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (u y : List Bool) (x : List Bool) (hu : u = dPref x ∨ u = dPref x ++ [true]) :
    (flip bind (N M p q eIn eOut inv).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none, none),
              stk := mk M (bitEncode (u, y)) [] [] [] [] [] [] []
                [] [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.dStart false)), var := (M.initialState, none, none),
             stk := mk M (bitEncode y) (dPref (bitEncode (dPref x))).reverse [] [] [] [] [] []
               (List.replicate x.length true) [] [] [] [] [] [] [] (fun _ => []) } := by
  rcases hu with rfl | rfl
  · have henc : bitEncode (dPref x, y) =
        dPref (bitEncode (dPref x)) ++ (false :: bitEncode y) := by
      change delimit (bitEncode (dPref x)) ++ bitEncode y = _
      have hd : delimit (bitEncode (dPref x)) = dPref (bitEncode (dPref x)) ++ [false] := by
        rw [← List.append_nil (bitEncode (dPref x)), delimit_append]; simp [delimit]
      rw [hd, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_px_dPref M p q eIn eOut inv x (false :: bitEncode y) [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.getD, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  · have henc : bitEncode (dPref x ++ [true], y) =
        dPref (bitEncode (dPref x)) ++
        (true :: true :: true :: true :: true :: false :: false :: bitEncode y) := by
      change delimit (bitEncode (dPref x ++ [true])) ++ bitEncode y = _
      rw [bitEncode_append, delimit_append, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_px_dPref M p q eIn eOut inv x
      (true :: true :: true :: true :: true :: false :: false :: bitEncode y) [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.getD, beq_self_eq_true, Bool.false_eq_true, cond_true,
      cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]

private lemma run_ps (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (S rest xc n t : List Bool) :
    (flip bind (N M p q eIn eOut inv).step)^[S.length + 1]
      (some { l := some (.inr .ps), var := (M.initialState, none, none),
              stk := mk M (delimit (bitEncode S) ++ rest) xc [] [] [] [] [] []
                n [] [] [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr .revS), var := (M.initialState, none, none),
             stk := mk M rest xc [] [] [] [] [] []
               n [] [] [] [] (S.reverse ++ t) [] [] (fun _ => []) } := by
  induction S generalizing t with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (b :: bs)) ++ rest =
        true :: true :: true :: b :: true :: false :: (delimit (bitEncode bs) ++ rest) := rfl
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .ps), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (b :: bs)) ++ rest) xc [] [] [] [] [] []
                  n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .ps), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode bs) ++ rest) xc [] [] [] [] [] []
                 n [] [] [] [] (b :: t) [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: t)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_revS (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (i xc srem n t : List Bool) :
    (flip bind (N M p q eIn eOut inv).step)^[t.length + 1]
      (some { l := some (.inr .revS), var := (M.initialState, none, none),
              stk := mk M i xc [] srem [] [] [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr .py), var := (M.initialState, none, none),
             stk := mk M i xc [] (t.reverse ++ srem) [] [] [] [] n [] [] [] [] [] [] [] (fun _ => []) } := by
  induction t generalizing srem with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .revS), var := (M.initialState, none, none),
                stk := mk M i xc [] srem [] [] [] [] n [] [] [] [] (b :: bs) [] [] (fun _ => []) }) =
        some { l := some (.inr .revS), var := (M.initialState, none, none),
               stk := mk M i xc [] (b :: srem) [] [] [] [] n [] [] [] [] bs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: srem)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_py (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (y xc srem n t : List Bool) (yl : ℕ) :
    (flip bind (N M p q eIn eOut inv).step)^[y.length + 1]
      (some { l := some (.inr .py), var := (M.initialState, none, none),
              stk := mk M (bitEncode y) xc [] srem [] (List.replicate yl true) [] []
                n [] [] [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr .revY), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem [] (List.replicate (yl + y.length) true) [] []
               n [] [] [] [] (y.reverse ++ t) [] [] (fun _ => []) } := by
  induction y generalizing t yl with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : bitEncode (b :: bs) = true :: b :: false :: bitEncode bs := rfl
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .py), var := (M.initialState, none, none),
                stk := mk M (bitEncode (b :: bs)) xc [] srem [] (List.replicate yl true) [] []
                  n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .py), var := (M.initialState, none, none),
               stk := mk M (bitEncode bs) xc [] srem [] (List.replicate (yl + 1) true) [] []
                 n [] [] [] [] (b :: t) [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (b :: t) (yl + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_revY (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl n t : List Bool) :
    (flip bind (N M p q eIn eOut inv).step)^[t.length + 1]
      (some { l := some (.inr .revY), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAddP ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem (t.reverse ++ yb) yl [] [] n [] [] [] [] [] [] [] (fun _ => []) } := by
  induction t generalizing yb with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .revY), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] n [] [] [] [] (b :: bs) [] [] (fun _ => []) }) =
        some { l := some (.inr .revY), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem (b :: yb) yl [] [] n [] [] [] [] bs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: yb)]
    simp [List.reverse_cons, List.append_assoc]

private def horner (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => horner p n k * n + p.coeff (p.natDegree - k)

private lemma horner_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      horner p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i := by
  intro k
  induction k with
  | zero => intro _; simp [horner]
  | succ k ih =>
    intro hk
    rw [horner, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_zero]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, pow_succ]
      congr 2; omega
    · congr 1; omega

private lemma horner_eval (p : Polynomial ℕ) (n : ℕ) :
    horner p n (p.natDegree + 1) = p.eval n := by
  rw [horner_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _; simp

private lemma horner_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    horner p n k ≤ p.eval (n + 1) := by
  rw [horner_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i ≤
      ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * (n + 1) ^ (p.natDegree + 1 - k + i) := by
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i _))
  refine le_trans h1 ?_
  set off := p.natDegree + 1 - k
  have hsub : (Finset.range k).image (fun i => off + i) ⊆ Finset.range (p.natDegree + 1) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega
  have hinj : Set.InjOn (fun i => off + i) (Finset.range k) := fun a _ b _ h => by dsimp only at h; omega
  have himg : ∑ i ∈ (Finset.range k).image (fun i => off + i), p.coeff i * (n + 1) ^ i =
      ∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i) :=
    Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_sum_of_subset hsub

private lemma run_hMulMoveP (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin p.natDegree) (xc srem yb yl : List Bool) (n : ℕ) :
    ∀ (b t : ℕ), (flip bind (N M p q eIn eOut inv).step)^[b + 1]
      (some { l := some (.inr (.hMulMoveP j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuterP j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
               [] (List.replicate (b + t) true) [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro t; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ b ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulMoveP j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                  (List.replicate (b + 1) true) (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMoveP j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                 (List.replicate b true) (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopyP (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin p.natDegree) (xc srem yb yl : List Bool) (t : ℕ) :
    ∀ (n b nt : ℕ), (flip bind (N M p q eIn eOut inv).step)^[n + 1]
      (some { l := some (.inr (.hMulCopyP j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulRestP j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] [] [] []
               (List.replicate (n + b) true) (List.replicate t true) (List.replicate (n + nt) true) [] (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    intro b nt; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ n ih =>
    intro b nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulCopyP j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate (n + 1) true) [] [] []
                  (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopyP j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                 (List.replicate (b + 1) true) (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulRestP (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin p.natDegree) (xc srem yb yl : List Bool) (b t : ℕ) :
    ∀ (nt n : ℕ), (flip bind (N M p q eIn eOut inv).step)^[nt + 1]
      (some { l := some (.inr (.hMulRestP j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuterP j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate (nt + n) true) [] [] []
               (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro n; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ nt ih =>
    intro n; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulRestP j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                  (List.replicate b true) (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulRestP j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate (n + 1) true) [] [] []
                 (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (n + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuterP (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin p.natDegree) (xc srem yb yl : List Bool) (n : ℕ) :
    ∀ (t b : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t * (2 * n + 3) + 1]
      (some { l := some (.inr (.hMulOuterP j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAddP ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
               (List.replicate (t * n + b) true) [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro b; rw [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro b
    have hsplit : (t + 1) * (2 * n + 3) + 1 = (t * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulOuterP j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                  (List.replicate b true) (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopyP j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                 (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have h2 := run_hMulCopyP M p q eIn eOut inv j xc srem yb yl t n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRestP M p q eIn eOut inv j xc srem yb yl (n + b) t n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    have hring : t * n + (n + b) = (t + 1) * n + b := by ring
    rw [hring]

private lemma run_hornerP_from (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl : List Bool) (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ p.natDegree),
      ∃ steps ≤ (r + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        (flip bind (N M p q eIn eOut inv).step)^[steps]
          (some { l := some (.inr (.hAddP ⟨p.natDegree - r, by omega⟩)),
                  var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                    (List.replicate (horner p n (p.natDegree - r) * n) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .saveM), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                   (List.replicate (p.eval n) true) [] [] [] (fun _ => []) } := by
  intro r; induction r with
  | zero =>
    intro _
    refine ⟨1, by omega, ?_⟩
    have hcoeff : p.coeff 0 + horner p n p.natDegree * n = p.eval n := by
      rw [← horner_eval p n, horner, Nat.sub_self, Nat.add_comm]
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, Nat.sub_zero,
      Nat.sub_self, lt_self_iff_false, ↓reduceDIte]
    apply congrArg some
    erw [stepAux_pushMany]
    simp only [lt_self_iff_false, ↓reduceDIte, TM2.stepAux]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    rw [← List.replicate_add, Nat.sub_self, hcoeff]
  | succ r ih =>
    intro hr
    set k := p.natDegree - (r + 1)
    have hklt : k < p.natDegree := by omega
    have hk1 : k + 1 = p.natDegree - r := by omega
    set v := horner p n (k + 1)
    have hv_eq : p.coeff (p.natDegree - k) + horner p n k * n = v := by
      change p.coeff (p.natDegree - k) + horner p n k * n =
        horner p n k * n + p.coeff (p.natDegree - k)
      omega
    have hv_le : v ≤ p.eval (n + 1) := horner_le_eval_succ p n (k + 1) (by omega)
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hAddP ⟨k, by omega⟩)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                  (List.replicate (horner p n k * n) true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMoveP ⟨k, hklt⟩)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) [] [] []
                 (List.replicate v true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, hklt, ↓reduceDIte]
      apply congrArg some
      erw [stepAux_pushMany]
      simp only [hklt, ↓reduceDIte, TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      rw [← List.replicate_add, hv_eq]
    have h2 := run_hMulMoveP M p q eIn eOut inv ⟨k, hklt⟩ xc srem yb yl n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuterP M p q eIn eOut inv ⟨k, hklt⟩ xc srem yb yl n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (by omega)
    refine ⟨sRest + (v * (2 * n + 3) + 1) + (v + 1) + 1, ?_, ?_⟩
    · have hstep : (v * (2 * n + 3) + 1) + (v + 1) + 1 ≤ p.eval (n + 1) * (2 * n + 4) + 3 := by
        have hmul : v * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
          Nat.mul_le_mul_right _ hv_le
        linarith
      have hrw : (r + 1 + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
          (r + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, h2, Function.iterate_add_apply]
      have hnext : (⟨k + 1, Nat.succ_lt_succ hklt⟩ : Fin (p.natDegree + 1)) =
          ⟨p.natDegree - r, by omega⟩ := Fin.ext hk1
      rw [hnext] at h3
      rw [h3]
      have hv_k : v * n = horner p n (p.natDegree - r) * n := by simp [v, hk1]
      rw [hv_k]
      exact hrunRest

private lemma run_saveM (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl n : List Bool) :
    ∀ (b ms jr : ℕ), (flip bind (N M p q eIn eOut inv).step)^[b + 1]
      (some { l := some (.inr .saveM), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] n
                (List.replicate ms true) [] (List.replicate jr true) (List.replicate b true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAddQ ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] n
               (List.replicate (b + ms) true) [] (List.replicate (b + jr + 1) true) [] [] [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro ms jr; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update, List.replicate_succ]
  | succ b ih =>
    intro ms jr; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .saveM), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] n
                  (List.replicate ms true) [] (List.replicate jr true) (List.replicate (b + 1) true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .saveM), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] n
                 (List.replicate (ms + 1) true) [] (List.replicate (jr + 1) true) (List.replicate b true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (ms + 1) (jr + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulMoveQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin q.natDegree) (xc srem yb yl ms jr : List Bool) (n : ℕ) :
    ∀ (b t : ℕ), (flip bind (N M p q eIn eOut inv).step)^[b + 1]
      (some { l := some (.inr (.hMulMoveQ j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuterQ j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
               [] (List.replicate (b + t) true) [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro t; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ b ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulMoveQ j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                  (List.replicate (b + 1) true) (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMoveQ j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                 (List.replicate b true) (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopyQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin q.natDegree) (xc srem yb yl ms jr : List Bool) (t : ℕ) :
    ∀ (n b nt : ℕ), (flip bind (N M p q eIn eOut inv).step)^[n + 1]
      (some { l := some (.inr (.hMulCopyQ j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulRestQ j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms [] jr
               (List.replicate (n + b) true) (List.replicate t true) (List.replicate (n + nt) true) [] (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    intro b nt; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ n ih =>
    intro b nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulCopyQ j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate (n + 1) true) ms [] jr
                  (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopyQ j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                 (List.replicate (b + 1) true) (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulRestQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin q.natDegree) (xc srem yb yl ms jr : List Bool) (b t : ℕ) :
    ∀ (nt n : ℕ), (flip bind (N M p q eIn eOut inv).step)^[nt + 1]
      (some { l := some (.inr (.hMulRestQ j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuterQ j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate (nt + n) true) ms [] jr
               (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro n; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ nt ih =>
    intro n; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulRestQ j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                  (List.replicate b true) (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulRestQ j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate (n + 1) true) ms [] jr
                 (List.replicate b true) (List.replicate t true) (List.replicate nt true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (n + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuterQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (j : Fin q.natDegree) (xc srem yb yl ms jr : List Bool) (n : ℕ) :
    ∀ (t b : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t * (2 * n + 3) + 1]
      (some { l := some (.inr (.hMulOuterQ j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAddQ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
               (List.replicate (t * n + b) true) [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro b; rw [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro b
    have hsplit : (t + 1) * (2 * n + 3) + 1 = (t * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hMulOuterQ j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                  (List.replicate b true) (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopyQ j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                 (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have h2 := run_hMulCopyQ M p q eIn eOut inv j xc srem yb yl ms jr t n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRestQ M p q eIn eOut inv j xc srem yb yl ms jr (n + b) t n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    have hring : t * n + (n + b) = (t + 1) * n + b := by ring
    rw [hring]

private lemma run_hornerQ_from (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms jr : List Bool) (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ q.natDegree),
      ∃ steps ≤ (r + 1) * (q.eval (n + 1) * (2 * n + 4) + 3),
        (flip bind (N M p q eIn eOut inv).step)^[steps]
          (some { l := some (.inr (.hAddQ ⟨q.natDegree - r, by omega⟩)),
                  var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                    (List.replicate (horner q n (q.natDegree - r) * n) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .drainN), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                   (List.replicate (q.eval n) true) [] [] [] (fun _ => []) } := by
  intro r; induction r with
  | zero =>
    intro _
    refine ⟨1, by omega, ?_⟩
    have hcoeff : q.coeff 0 + horner q n q.natDegree * n = q.eval n := by
      rw [← horner_eval q n, horner, Nat.sub_self, Nat.add_comm]
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, Nat.sub_zero,
      Nat.sub_self, lt_self_iff_false, ↓reduceDIte]
    apply congrArg some
    erw [stepAux_pushMany]
    simp only [lt_self_iff_false, ↓reduceDIte, TM2.stepAux]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    rw [← List.replicate_add, Nat.sub_self, hcoeff]
  | succ r ih =>
    intro hr
    set k := q.natDegree - (r + 1)
    have hklt : k < q.natDegree := by omega
    have hk1 : k + 1 = q.natDegree - r := by omega
    set v := horner q n (k + 1)
    have hv_eq : q.coeff (q.natDegree - k) + horner q n k * n = v := by
      change q.coeff (q.natDegree - k) + horner q n k * n =
        horner q n k * n + q.coeff (q.natDegree - k)
      omega
    have hv_le : v ≤ q.eval (n + 1) := horner_le_eval_succ q n (k + 1) (by omega)
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr (.hAddQ ⟨k, by omega⟩)), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                  (List.replicate (horner q n k * n) true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMoveQ ⟨k, hklt⟩)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr
                 (List.replicate v true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, hklt, ↓reduceDIte]
      apply congrArg some
      erw [stepAux_pushMany]
      simp only [hklt, ↓reduceDIte, TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      rw [← List.replicate_add, hv_eq]
    have h2 := run_hMulMoveQ M p q eIn eOut inv ⟨k, hklt⟩ xc srem yb yl ms jr n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuterQ M p q eIn eOut inv ⟨k, hklt⟩ xc srem yb yl ms jr n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (by omega)
    refine ⟨sRest + (v * (2 * n + 3) + 1) + (v + 1) + 1, ?_, ?_⟩
    · have hstep : (v * (2 * n + 3) + 1) + (v + 1) + 1 ≤ q.eval (n + 1) * (2 * n + 4) + 3 := by
        have hmul : v * (2 * n + 4) ≤ q.eval (n + 1) * (2 * n + 4) :=
          Nat.mul_le_mul_right _ hv_le
        linarith
      have hrw : (r + 1 + 1) * (q.eval (n + 1) * (2 * n + 4) + 3) =
          (r + 1) * (q.eval (n + 1) * (2 * n + 4) + 3) + (q.eval (n + 1) * (2 * n + 4) + 3) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, h2, Function.iterate_add_apply]
      have hnext : (⟨k + 1, Nat.succ_lt_succ hklt⟩ : Fin (q.natDegree + 1)) =
          ⟨q.natDegree - r, by omega⟩ := Fin.ext hk1
      rw [hnext] at h3
      rw [h3]
      have hv_k : v * n = horner q n (q.natDegree - r) * n := by simp [v, hk1]
      rw [hv_k]
      exact hrunRest

private lemma run_drainN (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms jr b : List Bool) (n : ℕ) :
    (flip bind (N M p q eIn eOut inv).step)^[n + 1]
      (some { l := some (.inr .drainN), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr b [] [] [] (fun _ => []) }) =
      some { l := some (.inr .saveQ), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms [] jr b [] [] [] (fun _ => []) } := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ n ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .drainN), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] (List.replicate (n + 1) true) ms [] jr b [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] (List.replicate n true) ms [] jr b [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_saveQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms jr : List Bool) :
    ∀ (b qs : ℕ), (flip bind (N M p q eIn eOut inv).step)^[b + 1]
      (some { l := some (.inr .saveQ), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr (List.replicate b true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr .addM), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate (b + qs) true) jr [] [] [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro qs; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ b ih =>
    intro qs; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .saveQ), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr (List.replicate (b + 1) true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .saveQ), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate (qs + 1) true) jr (List.replicate b true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (qs + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_addM (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl qs jr : List Bool) :
    ∀ (ms b t : ℕ), (flip bind (N M p q eIn eOut inv).step)^[ms + 1]
      (some { l := some (.inr .addM), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate ms true) qs jr
                (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr .restM0), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] [] qs jr
               (List.replicate (ms + b) true) (List.replicate (ms + t) true) [] [] (fun _ => []) } := by
  intro ms; induction ms with
  | zero =>
    intro b t; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ ms ih =>
    intro b t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .addM), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate (ms + 1) true) qs jr
                  (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr .addM), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate ms true) qs jr
                 (List.replicate (b + 1) true) (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restM0 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl qs jr b : List Bool) :
    ∀ (t ms : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t + 1]
      (some { l := some (.inr .restM0), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate ms true) qs jr b (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr .mulOuter), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate (t + ms) true) qs jr b [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro ms; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro ms; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restM0), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate ms true) qs jr b (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .restM0), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] (List.replicate (ms + 1) true) qs jr b (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (ms + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_mulCopy (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms jr t : List Bool) :
    ∀ (qs b nt : ℕ), (flip bind (N M p q eIn eOut inv).step)^[qs + 1]
      (some { l := some (.inr .mulCopy), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr
                (List.replicate b true) t (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr .mulRest), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms [] jr
               (List.replicate (qs + b) true) t (List.replicate (qs + nt) true) [] (fun _ => []) } := by
  intro qs; induction qs with
  | zero =>
    intro b nt; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ qs ih =>
    intro b nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .mulCopy), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate (qs + 1) true) jr
                  (List.replicate b true) t (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr .mulCopy), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr
                 (List.replicate (b + 1) true) t (List.replicate (nt + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_mulRest (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms jr b t : List Bool) :
    ∀ (nt qs : ℕ), (flip bind (N M p q eIn eOut inv).step)^[nt + 1]
      (some { l := some (.inr .mulRest), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr b t (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr .mulOuter), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate (nt + qs) true) jr b t [] [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro qs; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ nt ih =>
    intro qs; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .mulRest), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true) jr b t (List.replicate (nt + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr .mulRest), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate (qs + 1) true) jr b t (List.replicate nt true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (qs + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_mulOuter (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms : List Bool) (qs : ℕ) :
    ∀ (jr b t : ℕ), (flip bind (N M p q eIn eOut inv).step)^[jr * (2 * qs + 3) + 1]
      (some { l := some (.inr .mulOuter), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true)
                (List.replicate jr true) (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr .restJ0), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true)
               [] (List.replicate (jr * qs + b) true) (List.replicate (jr + t) true) [] [] (fun _ => []) } := by
  intro jr; induction jr with
  | zero =>
    intro b t; rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ jr ih =>
    intro b t
    have hsplit : (jr + 1) * (2 * qs + 3) + 1 = (jr * (2 * qs + 3) + 1) + (qs + 1) + (qs + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .mulOuter), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true)
                  (List.replicate (jr + 1) true) (List.replicate b true) (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr .mulCopy), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] ms (List.replicate qs true)
                 (List.replicate jr true) (List.replicate b true) (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    have h2 := run_mulCopy M p q eIn eOut inv xc srem yb yl ms (List.replicate jr true) (List.replicate (t + 1) true) qs b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_mulRest M p q eIn eOut inv xc srem yb yl ms (List.replicate jr true) (List.replicate (qs + b) true) (List.replicate (t + 1) true) qs 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (qs + b) (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hring : jr * qs + (qs + b) = (jr + 1) * qs + b := by ring
      rw [hring]
    · simp [Nat.add_comm, Nat.add_left_comm]

private lemma run_restJ0 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb yl ms qs b : List Bool) :
    ∀ (t jr : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t + 1]
      (some { l := some (.inr .restJ0), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb yl [] [] [] ms qs (List.replicate jr true) b (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl [] [] [] ms qs (List.replicate (t + jr) true) b [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro jr; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro jr; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restJ0), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb yl [] [] [] ms qs (List.replicate jr true) b (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .restJ0), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb yl [] [] [] ms qs (List.replicate (jr + 1) true) b (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (jr + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_cmpLen_le (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb ms qs jr : List Bool) :
    ∀ (b yl : ℕ), b ≤ yl →
      (flip bind (N M p q eIn eOut inv).step)^[b + 1]
        (some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr (List.replicate b true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainYLen), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb (List.replicate (yl - b) true) [] [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro yl _; rw [Nat.zero_add, Nat.sub_zero, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ b ih =>
    intro yl hle
    cases yl with
    | zero => omega
    | succ yl =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem yb (List.replicate (yl + 1) true) [] [] [] ms qs jr (List.replicate (b + 1) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr (List.replicate b true) [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [h1]; exact ih yl (by omega)

private lemma run_cmpLen_gt (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb ms qs jr : List Bool) :
    ∀ (yl b : ℕ), yl < b →
      (flip bind (N M p q eIn eOut inv).step)^[yl + 1]
        (some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr (List.replicate b true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dStart inv)), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] [] [] [] ms qs jr (List.replicate (b - yl - 1) true) [] [] [] (fun _ => []) } := by
  intro yl; induction yl with
  | zero =>
    intro b hlt
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
        cond_true, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
  | succ yl ih =>
    intro b hlt
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem yb (List.replicate (yl + 1) true) [] [] [] ms qs jr (List.replicate (b + 1) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpLen), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr (List.replicate b true) [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [h1]; exact ih b (by omega)

private lemma run_drainYLen (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb ms qs jr : List Bool) (yl : ℕ) :
    (flip bind (N M p q eIn eOut inv).step)^[yl + 1]
      (some { l := some (.inr .drainYLen), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .takeZ), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] [] [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
  induction yl with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ yl ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .drainYLen), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb (List.replicate (yl + 1) true) [] [] [] ms qs jr [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainYLen), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb (List.replicate yl true) [] [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_takeZ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem qs jr : List Bool) :
    ∀ (m : ℕ) (yb zt : List Bool) (t : ℕ), m ≤ yb.length →
      (flip bind (N M p q eIn eOut inv).step)^[m + 1]
        (some { l := some (.inr .takeZ), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] [] zt [] (List.replicate m true) qs jr []
                  (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr .restM1), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem (yb.drop m) [] [] ((yb.take m).reverse ++ zt) [] [] qs jr []
                 (List.replicate (m + t) true) [] [] (fun _ => []) } := by
  intro m; induction m with
  | zero =>
    intro yb zt t _; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ m ih =>
    intro yb zt t hm
    cases yb with
    | nil => simp at hm
    | cons b bs =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .takeZ), var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem (b :: bs) [] [] zt [] (List.replicate (m + 1) true) qs jr []
                    (List.replicate t true) [] [] (fun _ => []) }) =
          some { l := some (.inr .takeZ), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem bs [] [] (b :: zt) [] (List.replicate m true) qs jr []
                   (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      rw [h1, ih bs (b :: zt) (t + 1) (by simp at hm; omega)]
      congr 1; congr 1; funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_restM1 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zt qs jr : List Bool) :
    ∀ (t ms : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t + 1]
      (some { l := some (.inr .restM1), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb [] [] zt [] (List.replicate ms true) qs jr [] (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr .revZ), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] [] zt [] (List.replicate (t + ms) true) qs jr [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro ms; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro ms; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restM1), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] [] zt [] (List.replicate ms true) qs jr [] (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .restM1), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] [] zt [] (List.replicate (ms + 1) true) qs jr [] (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (ms + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_revZ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb ms qs jr : List Bool) :
    ∀ (zt zb : List Bool), (flip bind (N M p q eIn eOut inv).step)^[zt.length + 1]
      (some { l := some (.inr .revZ), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb [] zb zt [] ms qs jr [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .jLoop), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] (zt.reverse ++ zb) [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
  intro zt; induction zt with
  | nil =>
    intro zb; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    intro zb; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .revZ), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb (b :: bs) [] ms qs jr [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .revZ), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] (b :: zb) bs [] ms qs jr [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: zb)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_copyX1 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (srem yb zb ms qs jr : List Bool) :
    ∀ (xc xt : List Bool), (flip bind (N M p q eIn eOut inv).step)^[xc.length + 1]
      (some { l := some (.inr .copyX1), var := (M.initialState, none, none),
              stk := mk M [] xc xt srem yb [] zb [] [] ms qs jr [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .copyX2), var := (M.initialState, none, none),
             stk := mk M [] [] (xc.reverse ++ xt) srem yb [] zb [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
  intro xc; induction xc with
  | nil =>
    intro xt; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    intro xt; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .copyX1), var := (M.initialState, none, none),
                stk := mk M [] (b :: bs) xt srem yb [] zb [] [] ms qs jr [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .copyX1), var := (M.initialState, none, none),
               stk := mk M [] bs (b :: xt) srem yb [] zb [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: xt)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_copyX2 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (srem yb zb ms qs jr : List Bool) :
    ∀ (xt xc a : List Bool), (flip bind (N M p q eIn eOut inv).step)^[xt.length + 1]
      (some { l := some (.inr .copyX2), var := (M.initialState, none, none),
              stk := mk M [] xc xt srem yb [] zb [] [] ms qs jr [] [] [] a (fun _ => []) }) =
      some { l := some (.inr .zip), var := (M.initialState, none, none),
             stk := mk M [] (xt.reverse ++ xc) [] srem yb [] zb [] [] ms qs jr [] [] [] (xt.reverse ++ a) (fun _ => []) } := by
  intro xt; induction xt with
  | nil =>
    intro xc a; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    intro xc a; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .copyX2), var := (M.initialState, none, none),
                stk := mk M [] xc (b :: bs) srem yb [] zb [] [] ms qs jr [] [] [] a (fun _ => []) }) =
        some { l := some (.inr .copyX2), var := (M.initialState, none, none),
               stk := mk M [] (b :: xc) bs srem yb [] zb [] [] ms qs jr [] [] [] (b :: a) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: xc) (b :: a)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_zip (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc yb qs jr : List Bool) :
    ∀ (k : ℕ) (zb srem zt a : List Bool) (t : ℕ), k ≤ zb.length →
      (flip bind (N M p q eIn eOut inv).step)^[k + 1]
        (some { l := some (.inr .zip), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb zt [] (List.replicate k true) qs jr []
                  (List.replicate t true) [] a (fun _ => []) }) =
        some { l := some (.inr .copyW), var := (M.initialState, none, none),
               stk := mk M [] xc [] (srem.drop k) yb [] (zb.drop k) ((zb.take k).reverse ++ zt) []
                 [] qs jr [] (List.replicate (k + t) true) []
                 (false :: (dPref (bitEncode (xorPad k zb srem))).reverse ++ a) (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro zb srem zt a t _; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      (simp [mk, update, xorPad]; try rfl)
  | succ k ih =>
    intro zb srem zt a t hk
    cases zb with
    | nil => simp at hk
    | cons z0 zs =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .zip), var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem yb [] (z0 :: zs) zt [] (List.replicate (k + 1) true) qs jr []
                    (List.replicate t true) [] a (fun _ => []) }) =
          some { l := some (.inr .zip), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem.tail yb [] zs (z0 :: zt) [] (List.replicate k true) qs jr []
                   (List.replicate (t + 1) true) []
                   (false :: true :: xor z0 (srem.head?.getD false) :: true :: true :: true :: a) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      have hdrop : srem.tail.drop k = srem.drop (k + 1) := by cases srem <;> simp
      rw [h1, ih zs srem.tail (z0 :: zt) _ (t + 1) (by simp at hk; omega)]
      congr 1; congr 1; funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      · exact hdrop
      · rfl
      · simp [List.reverse_cons, List.append_assoc]
      · simp [Nat.add_comm, Nat.add_left_comm]
      · have hrev : (dPref (bitEncode (xorPad (k + 1) (z0 :: zs) srem))).reverse =
            (dPref (bitEncode (xorPad k zs srem.tail))).reverse ++
            [false, true, xor z0 (srem.head?.getD false), true, true, true] := by
          change (true :: true :: true :: xor z0 (srem.head?.getD false) :: true :: false ::
            dPref (bitEncode (xorPad k zs srem.tail))).reverse = _
          simp [List.reverse_cons, List.append_assoc]
        simp [hrev, List.append_assoc]

private lemma run_copyW (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem zb zt jr t : List Bool) :
    ∀ (Q : ℕ) (yb a : List Bool) (nt : ℕ), Q ≤ yb.length →
      (flip bind (N M p q eIn eOut inv).step)^[Q + 1]
        (some { l := some (.inr .copyW), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb zt [] [] (List.replicate Q true) jr [] t
                  (List.replicate nt true) a (fun _ => []) }) =
        some { l := some (.inr .restM2), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem (yb.drop Q) [] zb zt [] [] [] jr [] t
                 (List.replicate (Q + nt) true) ((bitEncode (yb.take Q)).reverse ++ a) (fun _ => []) } := by
  intro Q; induction Q with
  | zero =>
    intro yb a nt _; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      (simp [mk, update]; try rfl)
  | succ Q ih =>
    intro yb a nt hQ
    cases yb with
    | nil => simp at hQ
    | cons w0 ws =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .copyW), var := (M.initialState, none, none),
                  stk := mk M [] xc [] srem (w0 :: ws) [] zb zt [] [] (List.replicate (Q + 1) true) jr [] t
                    (List.replicate nt true) a (fun _ => []) }) =
          some { l := some (.inr .copyW), var := (M.initialState, none, none),
                 stk := mk M [] xc [] srem ws [] zb zt [] [] (List.replicate Q true) jr [] t
                   (List.replicate (nt + 1) true) (false :: w0 :: true :: a) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      rw [h1, ih ws (false :: w0 :: true :: a) (nt + 1) (by simp at hQ; omega)]
      congr 1; congr 1; funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      · rfl
      · simp [Nat.add_comm, Nat.add_left_comm]
      · have hrev : (bitEncode (w0 :: ws.take Q)).reverse =
            (bitEncode (ws.take Q)).reverse ++ [false, w0, true] := by
          change (true :: w0 :: false :: bitEncode (ws.take Q)).reverse = _
          simp [List.reverse_cons, List.append_assoc]
        simp [hrev, List.append_assoc]

private lemma run_restM2 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb zt jr nt a : List Bool) :
    ∀ (t ms : ℕ), (flip bind (N M p q eIn eOut inv).step)^[t + 1]
      (some { l := some (.inr .restM2), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb [] zb zt [] (List.replicate ms true) [] jr [] (List.replicate t true) nt a (fun _ => []) }) =
      some { l := some (.inr .restQ2), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] zb zt [] (List.replicate (t + ms) true) [] jr [] [] nt a (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro ms; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro ms; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restM2), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb zt [] (List.replicate ms true) [] jr [] (List.replicate (t + 1) true) nt a (fun _ => []) }) =
        some { l := some (.inr .restM2), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] zb zt [] (List.replicate (ms + 1) true) [] jr [] (List.replicate t true) nt a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (ms + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restQ2 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb zt ms jr a : List Bool) :
    ∀ (nt qs : ℕ), (flip bind (N M p q eIn eOut inv).step)^[nt + 1]
      (some { l := some (.inr .restQ2), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb [] zb zt [] ms (List.replicate qs true) jr [] [] (List.replicate nt true) a (fun _ => []) }) =
      some { l := some (.inr .restZ), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] zb zt [] ms (List.replicate (nt + qs) true) jr [] [] [] a (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro qs; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ nt ih =>
    intro qs; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restQ2), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb zt [] ms (List.replicate qs true) jr [] [] (List.replicate (nt + 1) true) a (fun _ => []) }) =
        some { l := some (.inr .restQ2), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] zb zt [] ms (List.replicate (qs + 1) true) jr [] [] (List.replicate nt true) a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (qs + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restZ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb ms qs jr a : List Bool) :
    ∀ (zt zb : List Bool), (flip bind (N M p q eIn eOut inv).step)^[zt.length + 1]
      (some { l := some (.inr .restZ), var := (M.initialState, none, none),
              stk := mk M [] xc [] srem yb [] zb zt [] ms qs jr [] [] [] a (fun _ => []) }) =
      some { l := some (.inr .mvM), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] (zt.reverse ++ zb) [] [] ms qs jr [] [] [] a (fun _ => []) } := by
  intro zt; induction zt with
  | nil =>
    intro zb; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    intro zb; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .restZ), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb (b :: bs) [] ms qs jr [] [] [] a (fun _ => []) }) =
        some { l := some (.inr .restZ), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] (b :: zb) bs [] ms qs jr [] [] [] a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: zb)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_mvM (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb ms qs jr : List Bool) :
    ∀ (a : List Bool) (bs : List (M.Γ M.k₀)),
      (flip bind (N M p q eIn eOut inv).step)^[a.length + 1]
        (some { l := some (.inr .mvM), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] a
                  (update (fun _ => []) M.k₀ bs) }) =
        some (lC M p q eIn eOut inv xc srem yb zb ms qs jr
          (initList M (a.reverse.map eIn.symm ++ bs))) := by
  intro a; induction a with
  | nil =>
    intro bs; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false, lC, initList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hs : s = M.k₀
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
  | cons b as ih =>
    intro bs; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .mvM), var := (M.initialState, none, none),
                stk := mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] (b :: as)
                  (update (fun _ => []) M.k₀ bs) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none, none),
               stk := mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] as
                 (update (fun _ => []) M.k₀ (eIn.symm b :: bs)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hs : s = M.k₀
        · subst hs; simp [mk, update]
        · simp [mk, update, hs]
    rw [h1, ih (eIn.symm b :: bs)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private lemma step_afterM (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (xc srem yb zb ms qs jr : List Bool) (res : Bool) :
    flip bind (N M p q eIn eOut inv).step
      (some (lC M p q eIn eOut inv xc srem yb zb ms qs jr (haltList M [eOut.invFun res]))) =
      some { l := some (.inr (if res then .jLoop else .dStart inv)),
             var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb [] zb [] [] ms qs jr [] [] [] [] (fun _ => []) } := by
  have heq : eOut (eOut.invFun res) = res := eOut.apply_symm_apply res
  have hl : (haltList M [eOut.invFun res]).l = none := rfl
  have hstk : (haltList M [eOut.invFun res]).stk M.k₁ = [eOut.invFun res] := by simp [haltList]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC]
  rw [hl]
  dsimp only [N, prg, TM2.stepAux, mk]
  rw [hstk]
  cases res
  · simp only [List.head?_cons, List.tail_cons, Option.map_some, heq,
      Bool.false_eq_true, ↓reduceIte]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hs : s = M.k₁
      · subst hs; simp [mk, update]
      · simp [mk, update, hs, haltList]
  · simp only [List.head?_cons, List.tail_cons, Option.map_some, heq,
      ↓reduceIte, beq_self_eq_true, cond_true]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hs : s = M.k₁
      · subst hs; simp [mk, update]
      · simp [mk, update, hs, haltList]

private lemma run_drain (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (res : Bool) (i xc srem yb yl zb n ms qs jr b : List Bool) :
    ∃ steps ≤ i.length + xc.length + srem.length + yb.length + yl.length + zb.length +
        n.length + ms.length + qs.length + jr.length + b.length + 13,
      (flip bind (N M p q eIn eOut inv).step)^[steps]
        (some { l := some (.inr (.dStart res)), var := (M.initialState, none, none),
                stk := mk M i xc [] srem yb yl zb [] n ms qs jr b [] [] [] (fun _ => []) }) =
        some (haltList (N M p q eIn eOut inv) [eOut.symm res]) := by
  have h0 : flip bind (N M p q eIn eOut inv).step
      (some { l := some (.inr (.dStart res)), var := (M.initialState, none, none),
              stk := mk M i xc [] srem yb yl zb [] n ms qs jr b [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none, none),
             stk := mk M i xc [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  have h1 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dInp), var := (M.initialState, none, none),
              stk := mk M l xc [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dX), var := (M.initialState, none, none),
             stk := mk M [] xc [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dInp), var := (M.initialState, none, none),
                  stk := mk M (c :: cs) xc [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none, none),
                 stk := mk M cs xc [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dX), var := (M.initialState, none, none),
              stk := mk M [] l [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dS), var := (M.initialState, none, none),
             stk := mk M [] [] [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dX), var := (M.initialState, none, none),
                  stk := mk M [] (c :: cs) [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dX), var := (M.initialState, none, none),
                 stk := mk M [] cs [] srem yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dS), var := (M.initialState, none, none),
              stk := mk M [] [] [] l yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dY), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dS), var := (M.initialState, none, none),
                  stk := mk M [] [] [] (c :: cs) yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dS), var := (M.initialState, none, none),
                 stk := mk M [] [] [] cs yb yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dY), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] l yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dYL), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dY), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] (c :: cs) yl zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dY), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] cs yl zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h5 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dYL), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] l zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dZ), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dYL), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] (c :: cs) zb [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dYL), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] cs zb [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h6 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dZ), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] l [] n ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dN), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] n ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dZ), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] (c :: cs) [] n ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dZ), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] cs [] n ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h7 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dN), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] l ms qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dM), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] ms qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dN), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] (c :: cs) ms qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dN), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] cs ms qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h8 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dM), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] l qs jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dQ), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] qs jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dM), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] (c :: cs) qs jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dM), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] cs qs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h9 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dQ), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] l jr b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dJ), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] [] jr b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dQ), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] (c :: cs) jr b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dQ), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] cs jr b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h10 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dJ), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] [] l b [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dB), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] b [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dJ), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] [] (c :: cs) b [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dJ), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] [] cs b [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h11 : ∀ l : List Bool, (flip bind (N M p q eIn eOut inv).step)^[l.length + 1]
      (some { l := some (.inr .dB), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] l [] [] [res] (fun _ => []) }) =
      some { l := some (.inr .dOut), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p q eIn eOut inv).step
          (some { l := some (.inr .dB), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] (c :: cs) [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dB), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] cs [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h12 : flip bind (N M p q eIn eOut inv).step
      (some { l := some (.inr .dOut), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [res] (fun _ => []) }) =
      some (haltList (N M p q eIn eOut inv) [eOut.symm res]) := by
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.getD, haltList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hs : s = M.k₁
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
  refine ⟨1 + (b.length + 1) + (jr.length + 1) + (qs.length + 1) + (ms.length + 1) +
      (n.length + 1) + (zb.length + 1) + (yl.length + 1) + (yb.length + 1) +
      (srem.length + 1) + (xc.length + 1) + (i.length + 1) + 1, by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_one, h0,
      Function.iterate_add_apply, h1 i,
      Function.iterate_add_apply, h2 xc,
      Function.iterate_add_apply, h3 srem,
      Function.iterate_add_apply, h4 yb,
      Function.iterate_add_apply, h5 yl,
      Function.iterate_add_apply, h6 zb,
      Function.iterate_add_apply, h7 n,
      Function.iterate_add_apply, h8 ms,
      Function.iterate_add_apply, h9 qs,
      Function.iterate_add_apply, h10 jr,
      Function.iterate_add_apply, h11 b,
      Function.iterate_one, h12]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma run_jLoop (M : FinTM2) (p q T : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (inv : Bool)
    (V : List Bool × List Bool → Bool)
    (hM : ∀ arg : List Bool × List Bool,
      ∃ s ≤ T.eval (bitEncode arg).length,
        (flip bind M.step)^[s] (some (initList M ((bitEncode arg).map eIn.symm))) =
          some (haltList M [eOut.symm (V arg)]))
    (x S y : List Bool) (m Q : ℕ)
    (hy : m + (m + 1) * Q ≤ y.length) :
    ∀ (rem j : ℕ), rem + j = m + 1 →
      ∃ steps ≤ (rem + 1) * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
          36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40),
        (flip bind (N M p q eIn eOut inv).step)^[steps]
          (some { l := some (.inr .jLoop), var := (M.initialState, none, none),
                  stk := mk M [] (dPref (bitEncode (delimit x))).reverse []
                    (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                    (List.replicate m true) (List.replicate Q true) (List.replicate rem true)
                    [] [] [] [] (fun _ => []) }) =
          some (haltList (N M p q eIn eOut inv) [eOut.symm (xor inv
            ((List.range rem).all fun k =>
              V (delimit x ++ xorPad m (y.take m) (S.drop ((j + k) * m)),
                (y.drop (m + (j + k) * Q)).take Q)))]) := by
  intro rem; induction rem with
  | zero =>
    intro j _
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M p q eIn eOut inv (!inv) []
      (dPref (bitEncode (delimit x))).reverse (S.drop (j * m)) (y.drop (m + j * Q))
      [] (y.take m) [] (List.replicate m true) (List.replicate Q true) [] []
    have hxc_len : (dPref (bitEncode (delimit x))).reverse.length = 12 * x.length + 6 := by
      rw [List.length_reverse, len_dPref, len_bitEncode_list, len_delimit]; omega
    have hsr_len : (S.drop (j * m)).length ≤ S.length := by simp
    have hyb_len : (y.drop (m + j * Q)).length ≤ y.length := by simp
    have hzb_len : (y.take m).length ≤ m := List.length_take_le m y
    have hstep0 : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .jLoop), var := (M.initialState, none, none),
                stk := mk M [] (dPref (bitEncode (delimit x))).reverse []
                  (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                  (List.replicate m true) (List.replicate Q true) []
                  [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dStart (!inv))), var := (M.initialState, none, none),
               stk := mk M [] (dPref (bitEncode (delimit x))).reverse []
                 (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                 (List.replicate m true) (List.replicate Q true) []
                 [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    refine ⟨sD + 1, ?_, ?_⟩
    · simp only [List.length_nil, List.length_replicate, hxc_len] at hsD
      omega
    · simp only [List.replicate_zero]
      rw [Function.iterate_add_apply, Function.iterate_one, hstep0]
      simpa using hrunD
  | succ rem ih =>
    intro j hsum
    have hm_le : m ≤ y.length := by omega
    have hzb_len : (y.take m).length = m := List.length_take_of_le hm_le
    have hQ_le : Q ≤ (y.drop (m + j * Q)).length := by
      rw [List.length_drop]
      have hmul : (j + 1) * Q ≤ (m + 1) * Q := Nat.mul_le_mul_right Q (by omega)
      have hexp : (j + 1) * Q = j * Q + Q := by ring
      omega
    set xc := (dPref (bitEncode (delimit x))).reverse
    have hxc_len : xc.length = 12 * x.length + 6 := by
      simp only [xc, List.length_reverse, len_dPref, len_bitEncode_list, len_delimit]; omega
    set xorj := xorPad m (y.take m) (S.drop (j * m))
    set wj := (y.drop (m + j * Q)).take Q
    set argj : List Bool × List Bool := (delimit x ++ xorj, wj)
    have harg_enc : (bitEncode argj).reverse =
        (bitEncode wj).reverse ++ (false :: (dPref (bitEncode xorj)).reverse ++ xc) := by
      change (delimit (bitEncode (delimit x ++ xorj)) ++ bitEncode wj).reverse = _
      rw [List.reverse_append, bitEncode_append, delimit_append]
      have hd : delimit (bitEncode xorj) = dPref (bitEncode xorj) ++ [false] := by
        rw [← List.append_nil (bitEncode xorj), delimit_append]; simp [delimit]
      rw [hd, List.reverse_append, List.reverse_append]
      simp [xc]
    have harg_len : (bitEncode argj).length = 12 * x.length + 6 * m + 3 * Q + 7 := by
      change (delimit (bitEncode (delimit x ++ xorj)) ++ bitEncode wj).length = _
      rw [List.length_append, len_delimit, len_bitEncode_list, List.length_append,
        len_delimit, len_xorPad, len_bitEncode_list]
      have hwlen : wj.length = Q := List.length_take_of_le hQ_le
      omega
    have hstepJ : flip bind (N M p q eIn eOut inv).step
        (some { l := some (.inr .jLoop), var := (M.initialState, none, none),
                stk := mk M [] xc [] (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                  (List.replicate m true) (List.replicate Q true) (List.replicate (rem + 1) true)
                  [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .copyX1), var := (M.initialState, none, none),
               stk := mk M [] xc [] (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                 (List.replicate m true) (List.replicate Q true) (List.replicate rem true)
                 [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have hc1 := run_copyX1 M p q eIn eOut inv (S.drop (j * m)) (y.drop (m + j * Q)) (y.take m)
      (List.replicate m true) (List.replicate Q true) (List.replicate rem true) xc []
    simp only [List.append_nil] at hc1
    have hc2 := run_copyX2 M p q eIn eOut inv (S.drop (j * m)) (y.drop (m + j * Q)) (y.take m)
      (List.replicate m true) (List.replicate Q true) (List.replicate rem true) xc.reverse [] []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hc2
    have hzip := run_zip M p q eIn eOut inv xc (y.drop (m + j * Q))
      (List.replicate Q true) (List.replicate rem true) m (y.take m) (S.drop (j * m)) [] xc 0
      (by omega)
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero, List.drop_drop] at hzip
    have hzb_drop : (y.take m).drop m = [] := List.drop_eq_nil_of_le (by omega)
    have hzb_take : (y.take m).take m = y.take m := List.take_of_length_le (by omega)
    have hSdrop : j * m + m = (j + 1) * m := by ring
    rw [hzb_drop, hzb_take, hSdrop] at hzip
    have hcw := run_copyW M p q eIn eOut inv xc (S.drop ((j + 1) * m)) [] (y.take m).reverse
      (List.replicate rem true) (List.replicate m true) Q (y.drop (m + j * Q))
      (false :: (dPref (bitEncode xorj)).reverse ++ xc) 0 hQ_le
    simp only [List.replicate_zero, Nat.add_zero, List.drop_drop] at hcw
    have hyDrop : m + j * Q + Q = m + (j + 1) * Q := by ring
    rw [hyDrop, ← harg_enc] at hcw
    have hrm := run_restM2 M p q eIn eOut inv xc (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q))
      [] (y.take m).reverse (List.replicate rem true) (List.replicate Q true) (bitEncode argj).reverse m 0
    simp only [List.replicate_zero, Nat.add_zero] at hrm
    have hrq := run_restQ2 M p q eIn eOut inv xc (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q))
      [] (y.take m).reverse (List.replicate m true) (List.replicate rem true) (bitEncode argj).reverse Q 0
    simp only [List.replicate_zero, Nat.add_zero] at hrq
    have hrz := run_restZ M p q eIn eOut inv xc (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q))
      (List.replicate m true) (List.replicate Q true) (List.replicate rem true) (bitEncode argj).reverse
      (y.take m).reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, hzb_len] at hrz
    have hmv := run_mvM M p q eIn eOut inv xc (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q))
      (y.take m) (List.replicate m true) (List.replicate Q true) (List.replicate rem true)
      (bitEncode argj).reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
    have hupd0 : update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ [] = fun _ => [] := by
      funext k; by_cases hk : k = M.k₀
      · subst hk; simp [update]
      · simp [update, hk]
    rw [hupd0] at hmv
    obtain ⟨sM, hsM, hrunM⟩ := hM argj
    have hrunMN := iter_lC_active M p q eIn eOut inv xc (S.drop ((j + 1) * m))
      (y.drop (m + (j + 1) * Q)) (y.take m) (List.replicate m true) (List.replicate Q true)
      (List.replicate rem true) sM _ _ hrunM
    have hafter := step_afterM M p q eIn eOut inv xc (S.drop ((j + 1) * m))
      (y.drop (m + (j + 1) * Q)) (y.take m) (List.replicate m true) (List.replicate Q true)
      (List.replicate rem true) (V argj)
    have hrange : (List.range (rem + 1)).all (fun k =>
        V (delimit x ++ xorPad m (y.take m) (S.drop ((j + k) * m)),
          (y.drop (m + (j + k) * Q)).take Q)) =
        (V argj && (List.range rem).all (fun k =>
          V (delimit x ++ xorPad m (y.take m) (S.drop ((j + 1 + k) * m)),
            (y.drop (m + (j + 1 + k) * Q)).take Q))) := by
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      simp only [Nat.add_zero, Function.comp_def, argj, xorj, wj]
      congr 1
      congr 1
      funext k
      have h1 : j + k.succ = j + 1 + k := by omega
      rw [h1]
    set iterCost := 1 + sM + ((bitEncode argj).length + 1) + (m + 1) + (Q + 1) + (m + 1) +
      (Q + 1) + (m + 1) + (xc.length + 1) + (xc.length + 1) + 1
    have hiterCost : iterCost ≤ T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
        36 * x.length + 10 * m + 6 * Q + 30 := by
      simp only [iterCost, harg_len, hxc_len]
      rw [harg_len] at hsM
      omega
    have hreach : (flip bind (N M p q eIn eOut inv).step)^[iterCost]
        (some { l := some (.inr .jLoop), var := (M.initialState, none, none),
                stk := mk M [] xc [] (S.drop (j * m)) (y.drop (m + j * Q)) [] (y.take m) [] []
                  (List.replicate m true) (List.replicate Q true) (List.replicate (rem + 1) true)
                  [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (if V argj then .jLoop else .dStart inv)),
               var := (M.initialState, none, none),
               stk := mk M [] xc [] (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q)) [] (y.take m) [] []
                 (List.replicate m true) (List.replicate Q true) (List.replicate rem true)
                 [] [] [] [] (fun _ => []) } := by
      simp only [iterCost]
      rw [Function.iterate_add_apply, Function.iterate_one, hstepJ,
          Function.iterate_add_apply, hc1,
          Function.iterate_add_apply, hc2,
          Function.iterate_add_apply, hzip,
          Function.iterate_add_apply, hcw,
          Function.iterate_add_apply, hrm,
          Function.iterate_add_apply, hrq,
          Function.iterate_add_apply, hrz,
          Function.iterate_add_apply, hmv,
          Function.iterate_add_apply, hrunMN,
          Function.iterate_one]
      exact hafter
    cases hV : V argj with
    | false =>
      rw [hV] at hreach hrange
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hreach hrange
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M p q eIn eOut inv inv [] xc
        (S.drop ((j + 1) * m)) (y.drop (m + (j + 1) * Q)) [] (y.take m) []
        (List.replicate m true) (List.replicate Q true) (List.replicate rem true) []
      have hsr_len : (S.drop ((j + 1) * m)).length ≤ S.length := by simp
      have hyb_len : (y.drop (m + (j + 1) * Q)).length ≤ y.length := by simp
      refine ⟨sD + iterCost, ?_, ?_⟩
      · simp only [List.length_nil, List.length_replicate, hxc_len, hzb_len] at hsD
        have hrem_le : rem ≤ m := by omega
        have hstep1 : sD ≤ 12 * x.length + 3 * m + Q + S.length + y.length + 19 := by omega
        have hmul : 1 * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) ≤
            (rem + 1 + 1) * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 2 * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) ≤
            (rem + 1 + 1) * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [hrange, Function.iterate_add_apply, hreach]
        simpa using hrunD
    | true =>
      rw [hV] at hreach hrange
      simp only [↓reduceIte, Bool.true_and] at hreach hrange
      obtain ⟨sRest, hsRest, hrunRest⟩ := ih (j + 1) (by omega)
      refine ⟨sRest + iterCost, ?_, ?_⟩
      · have hrw : (rem + 1 + 1) * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) =
            (rem + 1) * (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) +
            (T.eval (12 * x.length + 6 * m + 3 * Q + 7) +
            36 * x.length + 10 * m + 6 * Q + S.length + y.length + 40) := by ring
        omega
      · rw [hrange, Function.iterate_add_apply, hreach]
        exact hrunRest

private theorem main_thm (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (hV : IsPolyTime V) (inv : Bool) :
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, S) =>
        xor inv (decide (p.eval x.length + (p.eval x.length + 1) * q.eval x.length ≤ uy.2.length) &&
          (List.range (p.eval x.length + 1)).all fun j =>
            V (delimit x ++ (List.range (p.eval x.length)).map
                (((uy.2.take (p.eval x.length)).foldr
                    (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                  (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
                    (2 ^ p.eval x.length) ^ j % 2 ^ p.eval x.length)).testBit),
              (uy.2.drop (p.eval x.length + j * q.eval x.length)).take (q.eval x.length)))) := by
  obtain ⟨M⟩ := hV
  let M' := N M.tm p q M.inputAlphabet M.outputAlphabet inv
  let P1 : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let Q1 : Polynomial ℕ := q.comp (Polynomial.X + 1)
  let T1 : Polynomial ℕ := M.time.comp (12 * Polynomial.X + 6 * P1 + 3 * Q1 + 7)
  let Ptot : Polynomial ℕ :=
    (P1 + 2) * (T1 + 40 * Polynomial.X + 12 * P1 + 8 * Q1 + 50) +
    (Polynomial.C (p.natDegree + 1)) * (P1 * (2 * Polynomial.X + 4) + 3) +
    (Polynomial.C (q.natDegree + 1)) * (Q1 * (2 * Polynomial.X + 4) + 3) +
    (P1 + 1) * (2 * Q1 + 3) + 20 * P1 + 10 * Q1 + 30 * Polynomial.X + 100
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := Ptot
    outputsFun := fun uy => ?_
  }⟩
  rcases uy with ⟨u, y⟩
  suffices hEx : ∃ s ≤ Ptot.eval (bitEncode (u, y)).length,
      (flip bind M'.step)^[s] (some (initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (u, y))))) =
        some (haltList M' (List.map M.outputAlphabet.invFun [
          match undelimit u with
          | none => false
          | some (x, S) =>
            xor inv (decide (p.eval x.length + (p.eval x.length + 1) * q.eval x.length ≤ y.length) &&
              (List.range (p.eval x.length + 1)).all fun j =>
                V (delimit x ++ (List.range (p.eval x.length)).map
                    (((y.take (p.eval x.length)).foldr
                        (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                      (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
                        (2 ^ p.eval x.length) ^ j % 2 ^ p.eval x.length)).testBit),
                  (y.drop (p.eval x.length + j * q.eval x.length)).take (q.eval x.length)))])) by
    exact Classical.choice (let ⟨s, hle, hs⟩ := hEx; ⟨⟨⟨s, hs⟩, hle⟩⟩)
  set L := (bitEncode (u, y)).length
  have hL_eq : L = 6 * u.length + 3 * y.length + 1 := by
    change (delimit (bitEncode u) ++ bitEncode y).length = _
    rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]; omega
  have hu_le : u.length ≤ L := by omega
  have hy_le : y.length ≤ L := by omega
  have hinit : initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (u, y))) =
      { l := some (.inr .px), var := (M.tm.initialState, none, none),
        stk := mk M.tm (bitEncode (u, y)) [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Equiv.invFun_as_coe, List.map_id, initList, M', N]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      rfl
  rw [hinit]
  have hM' : ∀ arg : List Bool × List Bool,
      ∃ s ≤ M.time.eval (bitEncode arg).length,
        (flip bind M.tm.step)^[s] (some (initList M.tm ((bitEncode arg).map M.inputAlphabet.symm))) =
          some (haltList M.tm [M.outputAlphabet.symm (V arg)]) := by
    intro arg
    obtain ⟨⟨s, hs⟩, hle⟩ := M.outputsFun arg
    exact ⟨s, hle, hs⟩
  have hPtot_eval : Ptot.eval L =
      (p.eval (L + 1) + 2) * (M.time.eval (12 * L + 6 * p.eval (L + 1) + 3 * q.eval (L + 1) + 7) +
        40 * L + 12 * p.eval (L + 1) + 8 * q.eval (L + 1) + 50) +
      (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 4) + 3) +
      (q.natDegree + 1) * (q.eval (L + 1) * (2 * L + 4) + 3) +
      (p.eval (L + 1) + 1) * (2 * q.eval (L + 1) + 3) +
      20 * p.eval (L + 1) + 10 * q.eval (L + 1) + 30 * L + 100 := by
    simp [Ptot, T1, P1, Q1, Polynomial.eval_comp]
  rcases undelimit_cases u with ⟨x, S, rfl, h_und⟩ | ⟨h_und, x, hu_eq⟩
  · rw [h_und]
    have hx_le : x.length ≤ L := by
      have : (delimit x ++ S).length = 2 * x.length + 1 + S.length := by
        rw [List.length_append, len_delimit]
      omega
    have hS_le : S.length ≤ L := by
      have : (delimit x ++ S).length = 2 * x.length + 1 + S.length := by
        rw [List.length_append, len_delimit]
      omega
    set m := p.eval x.length
    set Q := q.eval x.length
    have hm_le : m ≤ p.eval (L + 1) := eval_mono_nat p (by omega)
    have hQ_le : Q ≤ q.eval (L + 1) := eval_mono_nat q (by omega)
    have hp_x1 : p.eval (x.length + 1) ≤ p.eval (L + 1) := eval_mono_nat p (by omega)
    have hq_x1 : q.eval (x.length + 1) ≤ q.eval (L + 1) := eval_mono_nat q (by omega)
    set xc := (dPref (bitEncode (delimit x))).reverse
    have hxc_len : xc.length = 12 * x.length + 6 := by
      simp only [xc, List.length_reverse, len_dPref, len_bitEncode_list, len_delimit]; omega
    have hpx := run_px_ok M.tm p q M.inputAlphabet M.outputAlphabet inv x S y
    have hps := run_ps M.tm p q M.inputAlphabet M.outputAlphabet inv S (bitEncode y) xc (List.replicate x.length true) []
    simp only [List.append_nil] at hps
    have hrs := run_revS M.tm p q M.inputAlphabet M.outputAlphabet inv (bitEncode y) xc [] (List.replicate x.length true) S.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrs
    have hpy := run_py M.tm p q M.inputAlphabet M.outputAlphabet inv y xc S (List.replicate x.length true) [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hpy
    have hry := run_revY M.tm p q M.inputAlphabet M.outputAlphabet inv xc S [] (List.replicate y.length true)
      (List.replicate x.length true) y.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hry
    obtain ⟨sHP, hsHP, hrunHP⟩ := run_hornerP_from M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y
      (List.replicate y.length true) x.length p.natDegree le_rfl
    simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at hrunHP
    have hsm := run_saveM M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate x.length true) m 0 0
    simp only [List.replicate_zero, Nat.add_zero] at hsm
    obtain ⟨sHQ, hsHQ, hrunHQ⟩ := run_hornerQ_from M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y
      (List.replicate y.length true) (List.replicate m true) (List.replicate (m + 1) true)
      x.length q.natDegree le_rfl
    simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at hrunHQ
    have hdn := run_drainN M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate m true) (List.replicate (m + 1) true) (List.replicate Q true) x.length
    have hsq := run_saveQ M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate m true) (List.replicate (m + 1) true) Q 0
    simp only [List.replicate_zero, Nat.add_zero] at hsq
    have ham := run_addM M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate Q true) (List.replicate (m + 1) true) m 0 0
    simp only [List.replicate_zero, Nat.add_zero] at ham
    have hrm0 := run_restM0 M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate Q true) (List.replicate (m + 1) true) (List.replicate m true) m 0
    simp only [List.replicate_zero, Nat.add_zero] at hrm0
    have hmo := run_mulOuter M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate m true) Q (m + 1) m 0
    simp only [List.replicate_zero, Nat.add_zero] at hmo
    have hrj0 := run_restJ0 M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate y.length true)
      (List.replicate m true) (List.replicate Q true) (List.replicate ((m + 1) * Q + m) true) (m + 1) 0
    simp only [List.replicate_zero, Nat.add_zero] at hrj0
    set preCost := (m + 1 + 1) + ((m + 1) * (2 * Q + 3) + 1) + (m + 1) + (m + 1) + (Q + 1) +
      (x.length + 1) + sHQ + (m + 1) + sHP + (y.length + 1) + (y.length + 1) +
      (S.length + 1) + (S.length + 1) + (x.length + 1)
    have hpre : (flip bind M'.step)^[preCost]
        (some { l := some (.inr .px), var := (M.tm.initialState, none, none),
                stk := mk M.tm (bitEncode (delimit x ++ S, y)) [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .cmpLen), var := (M.tm.initialState, none, none),
               stk := mk M.tm [] xc [] S y (List.replicate y.length true) [] [] []
                 (List.replicate m true) (List.replicate Q true) (List.replicate (m + 1) true)
                 (List.replicate (m + (m + 1) * Q) true) [] [] [] (fun _ => []) } := by
      simp only [preCost, M']
      rw [Function.iterate_add_apply, hpx,
          Function.iterate_add_apply, hps,
          Function.iterate_add_apply, hrs,
          Function.iterate_add_apply, hpy,
          Function.iterate_add_apply, hry,
          Function.iterate_add_apply, hrunHP,
          Function.iterate_add_apply, hsm,
          Function.iterate_add_apply, hrunHQ,
          Function.iterate_add_apply, hdn,
          Function.iterate_add_apply, hsq,
          Function.iterate_add_apply, ham,
          Function.iterate_add_apply, hrm0,
          Function.iterate_add_apply, hmo,
          hrj0]
      congr 1; congr 1; funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, Nat.add_comm]
    have hHP_le : sHP ≤ (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 4) + 3) := by
      refine le_trans hsHP (Nat.mul_le_mul_left _ ?_)
      have hmul : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (L + 1) * (2 * L + 4) :=
        Nat.mul_le_mul hp_x1 (by omega)
      omega
    have hHQ_le : sHQ ≤ (q.natDegree + 1) * (q.eval (L + 1) * (2 * L + 4) + 3) := by
      refine le_trans hsHQ (Nat.mul_le_mul_left _ ?_)
      have hmul : q.eval (x.length + 1) * (2 * x.length + 4) ≤ q.eval (L + 1) * (2 * L + 4) :=
        Nat.mul_le_mul hq_x1 (by omega)
      omega
    have hmul_le : (m + 1) * (2 * Q + 3) ≤ (p.eval (L + 1) + 1) * (2 * q.eval (L + 1) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    by_cases hlen : m + (m + 1) * Q ≤ y.length
    · have hcmp := run_cmpLen_le M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate m true)
        (List.replicate Q true) (List.replicate (m + 1) true) (m + (m + 1) * Q) y.length hlen
      have hdyl := run_drainYLen M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate m true)
        (List.replicate Q true) (List.replicate (m + 1) true) (y.length - (m + (m + 1) * Q))
      have htz := run_takeZ M.tm p q M.inputAlphabet M.outputAlphabet inv xc S (List.replicate Q true)
        (List.replicate (m + 1) true) m y [] 0 (by omega)
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at htz
      have hrm1 := run_restM1 M.tm p q M.inputAlphabet M.outputAlphabet inv xc S (y.drop m) (y.take m).reverse
        (List.replicate Q true) (List.replicate (m + 1) true) m 0
      simp only [List.replicate_zero, Nat.add_zero] at hrm1
      have hrz0 := run_revZ M.tm p q M.inputAlphabet M.outputAlphabet inv xc S (y.drop m) (List.replicate m true)
        (List.replicate Q true) (List.replicate (m + 1) true) (y.take m).reverse []
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
        List.length_take_of_le (by omega : m ≤ y.length)] at hrz0
      obtain ⟨sLoop, hsLoop, hrunLoop⟩ := run_jLoop M.tm p q M.time M.inputAlphabet M.outputAlphabet inv V hM' x S y m Q hlen
        (m + 1) 0 (by omega)
      simp only [Nat.zero_mul, List.drop_zero, Nat.add_zero] at hrunLoop
      have hT_le : M.time.eval (12 * x.length + 6 * m + 3 * Q + 7) ≤
          M.time.eval (12 * L + 6 * p.eval (L + 1) + 3 * q.eval (L + 1) + 7) :=
        eval_mono_nat M.time (by omega)
      have hsLoop_le : sLoop ≤ (p.eval (L + 1) + 2) *
          (M.time.eval (12 * L + 6 * p.eval (L + 1) + 3 * q.eval (L + 1) + 7) +
            40 * L + 12 * p.eval (L + 1) + 8 * q.eval (L + 1) + 50) := by
        refine le_trans hsLoop (Nat.mul_le_mul (by omega) ?_)
        omega
      refine ⟨sLoop + (m + 1) + (m + 1) + (m + 1) + (y.length - (m + (m + 1) * Q) + 1) +
          (m + (m + 1) * Q + 1) + preCost, ?_, ?_⟩
      · rw [hPtot_eval]
        have hsum_y : (y.length - (m + (m + 1) * Q) + 1) + (m + (m + 1) * Q + 1) = y.length + 2 := by
          omega
        omega
      · rw [Function.iterate_add_apply, hpre,
            Function.iterate_add_apply, hcmp,
            Function.iterate_add_apply, hdyl,
            Function.iterate_add_apply, htz,
            Function.iterate_add_apply, hrm1,
            Function.iterate_add_apply, hrz0,
            hrunLoop]
        have hall_eq : ((List.range (m + 1)).all fun k =>
            V (delimit x ++ xorPad m (y.take m) (S.drop ((0 + k) * m)),
              (y.drop (m + (0 + k) * Q)).take Q)) =
            ((List.range (m + 1)).all fun j =>
              V (delimit x ++ (List.range m).map
                  (((y.take m).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                    (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 /
                      (2 ^ m) ^ j % 2 ^ m)).testBit),
                (y.drop (m + j * Q)).take Q)) := by
          congr 1
          funext j
          simp only [Nat.zero_add]
          rw [← map_range_testBit_eq_xorPad y S m j]
          rfl
        dsimp only
        rw [hall_eq, decide_eq_true hlen, Bool.true_and]
        rfl
    · have hlt : y.length < m + (m + 1) * Q := by omega
      have hcmp := run_cmpLen_gt M.tm p q M.inputAlphabet M.outputAlphabet inv xc S y (List.replicate m true)
        (List.replicate Q true) (List.replicate (m + 1) true) y.length (m + (m + 1) * Q) hlt
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm p q M.inputAlphabet M.outputAlphabet inv inv [] xc S y [] [] []
        (List.replicate m true) (List.replicate Q true) (List.replicate (m + 1) true)
        (List.replicate (m + (m + 1) * Q - y.length - 1) true)
      refine ⟨sD + (y.length + 1) + preCost, ?_, ?_⟩
      · rw [hPtot_eval]
        simp only [List.length_nil, List.length_replicate, hxc_len] at hsD
        have hbud_le : m + (m + 1) * Q - y.length - 1 ≤ (p.eval (L + 1) + 1) * (q.eval (L + 1) + 1) := by
          have h1 : (m + 1) * Q ≤ (p.eval (L + 1) + 1) * q.eval (L + 1) :=
            Nat.mul_le_mul (by omega) hQ_le
          have h2 : (p.eval (L + 1) + 1) * (q.eval (L + 1) + 1) =
              (p.eval (L + 1) + 1) * q.eval (L + 1) + p.eval (L + 1) + 1 := by ring
          omega
        have hprod_le : (p.eval (L + 1) + 1) * (q.eval (L + 1) + 1) ≤
            (p.eval (L + 1) + 2) * (M.time.eval (12 * L + 6 * p.eval (L + 1) + 3 * q.eval (L + 1) + 7) +
              40 * L + 12 * p.eval (L + 1) + 8 * q.eval (L + 1) + 50) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · rw [Function.iterate_add_apply, hpre, Function.iterate_add_apply, hcmp, hrunD]
        dsimp only
        rw [decide_eq_false hlen, Bool.false_and, Bool.xor_false]
        rfl
  · rw [h_und]
    have hx_le : x.length ≤ L := by
      rcases hu_eq with rfl | rfl
      · rw [len_dPref] at hu_le; omega
      · rw [List.length_append, len_dPref] at hu_le; omega
    have hpx := run_px_none M.tm p q M.inputAlphabet M.outputAlphabet inv u y x hu_eq
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm p q M.inputAlphabet M.outputAlphabet inv false (bitEncode y)
      (dPref (bitEncode (dPref x))).reverse [] [] [] [] (List.replicate x.length true) [] [] [] []
    have hxc_len : (dPref (bitEncode (dPref x))).reverse.length = 12 * x.length := by
      rw [List.length_reverse, len_dPref, len_bitEncode_list, len_dPref]; omega
    refine ⟨sD + (x.length + 1), ?_, ?_⟩
    · rw [hPtot_eval]
      simp only [List.length_nil, List.length_replicate, len_bitEncode_list, hxc_len] at hsD
      omega
    · rw [Function.iterate_add_apply, hpx, hrunD]
      rfl

private lemma not_all_eq_any {α : Type} (l : List α) (f : α → Bool) :
    (!(l.all f)) = l.any (fun a => !f a) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.all_cons, List.any_cons, Bool.not_and, ih]

theorem solution : OMA.R_ComplexityTheory_NP_ne_coNP_R12.H3 := by
  intro p q V hV
  have h := main_thm p q V hV true
  convert h using 1
  funext ⟨u, y⟩
  cases undelimit u with
  | none => rfl
  | some xS =>
    rcases xS with ⟨x, S⟩
    dsimp only
    rw [Bool.true_xor, Bool.not_and]
    congr 1
    · by_cases hle : p.eval x.length + (p.eval x.length + 1) * q.eval x.length ≤ y.length
      · have hlt : ¬ (y.length < p.eval x.length + (p.eval x.length + 1) * q.eval x.length) := by omega
        simp [hle, hlt]
      · have hlt : y.length < p.eval x.length + (p.eval x.length + 1) * q.eval x.length := by omega
        simp [hle, hlt]
    · exact (not_all_eq_any _ _).symm

end OMA.NPnecoNPR12H3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R12.H3 :=
  OMA.NPnecoNPR12H3.solution

