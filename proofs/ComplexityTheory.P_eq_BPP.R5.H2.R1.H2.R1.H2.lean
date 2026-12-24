import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1

-- Step ComplexityTheory.P_eq_BPP.R5.H2.R1.H2.R1.H2: Packed majority vote is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PeqBPPR5H2R1H2R1H2

private def xorPad : ℕ → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | m + 1, a, b => xor (a.head?.getD false) (b.head?.getD false) :: xorPad m a.tail b.tail

private lemma len_xorPad (m : ℕ) (a b : List Bool) : (xorPad m a b).length = m := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih => simp [xorPad, ih]

private def dPref : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: dPref xs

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

private def voteFun (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (yaz : List Bool × List Bool × List Bool) : Bool :=
  let m := p.eval yaz.1.length
  let k := 6 * (m + 2)
  let yes := ((List.range k).filter fun i =>
    R (yaz.1, xorPad m (yaz.2.1.drop (i * m)) yaz.2.2)).length
  decide (k < 2 * yes)

private inductive Aux
  | inp | yCopy | yTmp | aRem | zBuf | zTmp | nStk | mSave | iRem | yesCnt | noCnt | tmp | nTmp | acc
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .yCopy, .yTmp, .aRem, .zBuf, .zTmp, .nStk, .mSave, .iRem, .yesCnt, .noCnt, .tmp, .nTmp, .acc},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p : Polynomial ℕ)
  | py | pa | revA | pz | revZ
  | hAdd (j : Fin (p.natDegree + 1))
  | hMulMove (j : Fin p.natDegree)
  | hMulOuter (j : Fin p.natDegree)
  | hMulCopy (j : Fin p.natDegree)
  | hMulRest (j : Fin p.natDegree)
  | drainN | prepI
  | iLoop | cpY1 | cpY2 | zip | restM | restZ | mvM | afterM
  | cmpVote | dY | dA | dZ | dM | dYes | dNo | dOut (res : Bool)
  deriving DecidableEq

private def phEquiv (p : Polynomial ℕ) :
    Ph p ≃ Fin 24 ⊕ Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree) where
  toFun
    | .py => .inl 0 | .pa => .inl 1 | .revA => .inl 2 | .pz => .inl 3 | .revZ => .inl 4
    | .drainN => .inl 5 | .prepI => .inl 6 | .iLoop => .inl 7 | .cpY1 => .inl 8 | .cpY2 => .inl 9
    | .zip => .inl 10 | .restM => .inl 11 | .restZ => .inl 12 | .mvM => .inl 13 | .afterM => .inl 14
    | .cmpVote => .inl 15 | .dY => .inl 16 | .dA => .inl 17 | .dZ => .inl 18 | .dM => .inl 19
    | .dYes => .inl 20 | .dNo => .inl 21 | .dOut false => .inl 22 | .dOut true => .inl 23
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j))
    | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j))
    | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .py | .inl ⟨1, _⟩ => .pa | .inl ⟨2, _⟩ => .revA | .inl ⟨3, _⟩ => .pz
    | .inl ⟨4, _⟩ => .revZ | .inl ⟨5, _⟩ => .drainN | .inl ⟨6, _⟩ => .prepI | .inl ⟨7, _⟩ => .iLoop
    | .inl ⟨8, _⟩ => .cpY1 | .inl ⟨9, _⟩ => .cpY2 | .inl ⟨10, _⟩ => .zip | .inl ⟨11, _⟩ => .restM
    | .inl ⟨12, _⟩ => .restZ | .inl ⟨13, _⟩ => .mvM | .inl ⟨14, _⟩ => .afterM | .inl ⟨15, _⟩ => .cmpVote
    | .inl ⟨16, _⟩ => .dY | .inl ⟨17, _⟩ => .dA | .inl ⟨18, _⟩ => .dZ | .inl ⟨19, _⟩ => .dM
    | .inl ⟨20, _⟩ => .dYes | .inl ⟨21, _⟩ => .dNo | .inl ⟨22, _⟩ => .dOut false
    | .inl ⟨23, _⟩ => .dOut true
    | .inl ⟨_ + 24, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j
    | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j
    | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
    | .inr (.inr (⟨_ + 4, h⟩, _)) => absurd h (by omega)
  left_inv := by intro x; cases x with | dOut b => cases b <;> rfl | _ => rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (p : Polynomial ℕ) : Fintype (Ph p) :=
  Fintype.ofEquiv _ (phEquiv p).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) (p : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M p s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M p s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M p s₁) (lS M p s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .afterM

private def pushMany (M : FinTM2) (p : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushMany M p k n s)

private def prg (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph p → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | .inl l => lS M p (M.m l)
  | .inr .py =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun v => v.2.1.getD false) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .py)
        (.push (.inl .yCopy) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pa)
  | .inr .pa =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .tmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pa)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .revA)
  | .inr .revA =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .aRem) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revA)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .pz)
  | .inr .pz =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .tmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pz)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .revZ)
  | .inr .revZ =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .zBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revZ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAdd j) =>
    pushMany M p .mSave (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        .goto fun _ => .inr (.hMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainN
  | .inr (.hMulMove j) =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulMove j))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hMulOuter j))
  | .inr (.hMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopy j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRest j))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.hMulOuter j))
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainN)
        (pushMany M p .iRem 12 <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .prepI)
  | .inr .prepI =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         pushMany M p .iRem 6
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .prepI))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dOut false))
  | .inr .iLoop =>
    .pop (.inl .iRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cpY1)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cmpVote)
  | .inr .cpY1 =>
    .pop (.inl .yCopy) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .yTmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .cpY1)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cpY2)
  | .inr .cpY2 =>
    .pop (.inl .yTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .yCopy) (fun v => v.2.1.getD false) <|
         .push (.inl .acc) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .cpY2)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .zip)
  | .inr .zip =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .pop (.inl .aRem) (fun v o => (v.1, o, none)) <|
         .pop (.inl .zBuf) (fun v o => (v.1, v.2.1, o)) <|
         .branch (fun v => v.2.2.isSome)
           (.push (.inl .zTmp) (fun v => v.2.2.getD false) <|
            .push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun v => xor (v.2.1.getD false) (v.2.2.getD false)) <|
            .push (.inl .acc) (fun _ => false) <|
            .load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .zip)
           (.push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun v => xor (v.2.1.getD false) false) <|
            .push (.inl .acc) (fun _ => false) <|
            .load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .zip))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .restM)
  | .inr .restM =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restM)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .restZ)
  | .inr .restZ =>
    .pop (.inl .zTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .zBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restZ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .mvM)
  | .inr .mvM =>
    .pop (.inl .acc) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.1.getD false)) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mvM)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inl M.main)
  | .inr .afterM =>
    .pop (.inr M.k₁) (fun v o => (M.initialState, o.map eOut, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.push (.inl .yesCnt) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .iLoop)
        (.push (.inl .noCnt) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .iLoop)
  | .inr .cmpVote =>
    .pop (.inl .yesCnt) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.pop (.inl .noCnt) (fun v o => (v.1, o, none)) <|
         .branch (fun v => v.2.1.isSome)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cmpVote)
           (.push (.inl .acc) (fun _ => true) <|
            .load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .dY))
        (.push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .dY)
  | .inr .dY =>
    .pop (.inl .yCopy) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dY)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dA)
  | .inr .dA =>
    .pop (.inl .aRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dA)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dZ)
  | .inr .dZ =>
    .pop (.inl .zBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dZ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dM)
  | .inr .dM =>
    .pop (.inl .mSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dM)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dYes)
  | .inr .dYes =>
    .pop (.inl .yesCnt) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dYes)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dNo)
  | .inr .dNo =>
    .pop (.inl .noCnt) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dNo)
        (.pop (.inl .acc) (fun v o => (v.1, o, none)) <|
         .push (.inr M.k₁) (fun v => eOut.symm (v.2.1.getD false)) <|
         .load (fun v => (v.1, none, none)) <|
         .halt)
  | .inr (.dOut false) =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .mSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.dOut false))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .iLoop)
  | .inr (.dOut true) => .halt

private def N (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph p
    main := .inr .py
    σ := M.σ × Option Bool × Option Bool
    initialState := (M.initialState, none, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p eIn eOut }

private def mk (M : FinTM2)
    (i yc yt a z zt n m ir yes no t nt ac : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) :
    ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i | .inl .yCopy => yc | .inl .yTmp => yt | .inl .aRem => a
  | .inl .zBuf => z | .inl .zTmp => zt | .inl .nStk => n | .inl .mSave => m
  | .inl .iRem => ir | .inl .yesCnt => yes | .inl .noCnt => no | .inl .tmp => t
  | .inl .nTmp => nt | .inl .acc => ac | .inr k => ms k

private def lC (M : FinTM2) (p : Polynomial ℕ)
    (yc yt a z zt n m ir yes no t nt ac : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool) :=
  { l := match c.l with | some l => some (.inl l) | none => some (.inr .afterM)
    var := (c.var, none, none)
    stk := mk M [] yc yt a z zt n m ir yes no t nt ac c.stk }

private lemma stepAux_lS (M : FinTM2) (p : Polynomial ℕ)
    (yc yt a z zt n m ir yes no t nt ac : List Bool)
    (stmt : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)),
      TM2.stepAux (lS M p stmt) (v, none, none)
        (mk M [] yc yt a z zt n m ir yes no t nt ac S) =
        lC M p yc yt a z zt n m ir yes no t nt ac (TM2.stepAux stmt v S) := by
  induction stmt with
  | push k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] yc yt a z zt n m ir yes no t nt ac S) (.inr k) (f v :: S k) =
        mk M [] yc yt a z zt n m ir yes no t nt ac (update S k (f v :: S k)) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
      all_goals try simp [mk, update]
      by_cases hx : x = k
      · subst hx; simp [mk, update]
      · simp [mk, update, hx]
    rw [hstk]; exact ih v (update S k (f v :: S k))
  | peek k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    exact ih (f v (S k).head?) S
  | pop k f s ih =>
    intro v S
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] yc yt a z zt n m ir yes no t nt ac S) (.inr k) (S k).tail =
        mk M [] yc yt a z zt n m ir yes no t nt ac (update S k (S k).tail) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
      all_goals try simp [mk, update]
      by_cases hx : x = k
      · subst hx; simp [mk, update]
      · simp [mk, update, hx]
    rw [hstk]; exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih =>
    intro v S; dsimp only [lS, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    intro v S; dsimp only [lS, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    intro v S; rfl
  | halt =>
    intro v S; rfl

private lemma iter_lC (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc yt a z zt n m ir yes no t nt ac : List Bool) (steps : ℕ) :
    ∀ (c c' : TM2.Cfg M.Γ M.Λ M.σ),
      (flip bind M.step)^[steps] (some c) = some c' →
      (flip bind (N M p eIn eOut).step)^[steps]
        (some (lC M p yc yt a z zt n m ir yes no t nt ac c)) =
        some (lC M p yc yt a z zt n m ir yes no t nt ac c') := by
  induction steps with
  | zero => intro c c' h; simp only [Function.iterate_zero_apply] at h ⊢; cases h; rfl
  | succ s ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨cl, cv, cstk⟩
    cases cl with
    | none =>
      have hnone : flip bind M.step (some ⟨none, cv, cstk⟩) = none := rfl
      erw [hnone] at h
      have hnone2 : ∀ k, (flip bind M.step)^[k] none = none := by
        intro k; induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone2] at h; cases h
    | some lbl =>
      have hstepM : flip bind M.step (some ⟨some lbl, cv, cstk⟩) = some (TM2.stepAux (M.m lbl) cv cstk) := rfl
      have hstepN : flip bind (N M p eIn eOut).step
          (some (lC M p yc yt a z zt n m ir yes no t nt ac ⟨some lbl, cv, cstk⟩)) =
          some (lC M p yc yt a z zt n m ir yes no t nt ac (TM2.stepAux (M.m lbl) cv cstk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M p yc yt a z zt n m ir yes no t nt ac (M.m lbl) cv cstk)
      rw [hstepM] at h; rw [hstepN]; exact ih _ c' h

private lemma stepAux_pushMany_m (M : FinTM2) (p : Polynomial ℕ) (k : ℕ)
    (stmt : TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool))
    (v : M.σ × Option Bool × Option Bool)
    (i yc yt a z zt n m ir yes no t nt ac : List Bool) (ms : ∀ s : M.K, List (M.Γ s)) :
    TM2.stepAux (pushMany M p .mSave k stmt) v
      (mk M i yc yt a z zt n m ir yes no t nt ac ms) =
    TM2.stepAux stmt v
      (mk M i yc yt a z zt n (List.replicate k true ++ m) ir yes no t nt ac ms) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    dsimp only [pushMany, TM2.stepAux]
    have hupd : update (mk M i yc yt a z zt n m ir yes no t nt ac ms) (.inl .mSave)
        (true :: mk M i yc yt a z zt n m ir yes no t nt ac ms (.inl .mSave)) =
        mk M i yc yt a z zt n (true :: m) ir yes no t nt ac ms := by
      funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [hupd, ih (true :: m)]
    congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ']

private lemma stepAux_pushMany_ir (M : FinTM2) (p : Polynomial ℕ) (k : ℕ)
    (stmt : TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool))
    (v : M.σ × Option Bool × Option Bool)
    (i yc yt a z zt n m ir yes no t nt ac : List Bool) (ms : ∀ s : M.K, List (M.Γ s)) :
    TM2.stepAux (pushMany M p .iRem k stmt) v
      (mk M i yc yt a z zt n m ir yes no t nt ac ms) =
    TM2.stepAux stmt v
      (mk M i yc yt a z zt n m (List.replicate k true ++ ir) yes no t nt ac ms) := by
  induction k generalizing ir with
  | zero => rfl
  | succ k ih =>
    dsimp only [pushMany, TM2.stepAux]
    have hupd : update (mk M i yc yt a z zt n m ir yes no t nt ac ms) (.inl .iRem)
        (true :: mk M i yc yt a z zt n m ir yes no t nt ac ms (.inl .iRem)) =
        mk M i yc yt a z zt n m (true :: ir) yes no t nt ac ms := by
      funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [hupd, ih (true :: ir)]
    congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ']

private def horner (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => horner p n k * n + p.coeff (p.natDegree - k)

private lemma horner_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      horner p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i := by
  intro k; induction k with
  | zero => intro _; simp [horner]
  | succ k ih =>
    intro hk
    rw [horner, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_zero]
    have h0 : p.natDegree + 1 - (k + 1) = p.natDegree - k := by omega
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : p.natDegree + 1 - k + i = p.natDegree - k + (i + 1) := by omega
    rw [hi, pow_succ, mul_assoc]

private lemma horner_eval (p : Polynomial ℕ) (n : ℕ) :
    horner p n (p.natDegree + 1) = p.eval n := by
  rw [horner_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : p.natDegree + 1 - (p.natDegree + 1) + i = i := by omega
  rw [this]

private lemma horner_le_eval_succ (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1, horner p n k ≤ p.eval (n + 1) := by
  intro k hk
  rw [horner_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  set off := p.natDegree + 1 - k
  have h1 : ∑ i ∈ Finset.range k, p.coeff (off + i) * n ^ i ≤
      ∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i) := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i off))
  refine le_trans h1 ?_
  let f : ℕ → ℕ := fun j => p.coeff j * (n + 1) ^ j
  have h2 : ∑ i ∈ Finset.range k, f (off + i) =
      ∑ j ∈ (Finset.range k).image (fun i => off + i), f j :=
    (Finset.sum_image fun a _ b _ h => by omega).symm
  rw [show (∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i)) =
      ∑ i ∈ Finset.range k, f (off + i) from rfl, h2]
  exact Finset.sum_le_sum_of_subset fun j hj => by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega

private lemma run_py (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y rest : List Bool) :
    ∀ (yc : List Bool) (n : ℕ),
      (flip bind (N M p eIn eOut).step)^[y.length + 1]
        (some { l := some (.inr .py), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode y) ++ rest) yc [] [] [] []
                  (List.replicate n true) [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pa), var := (M.initialState, none, none),
               stk := mk M rest ((delimit (bitEncode y)).reverse ++ yc) [] [] [] []
                 (List.replicate (n + y.length) true) [] [] [] [] [] [] [] (fun _ => []) } := by
  induction y with
  | nil =>
    intro yc n
    rw [List.length_nil, Nat.zero_add, Nat.add_zero, Function.iterate_one]
    have hnil : delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest := rfl
    have hnil2 : (delimit (bitEncode ([] : List Bool))).reverse = [false] := rfl
    rw [hnil, hnil2]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_cons, List.tail_cons, Option.some.injEq, beq_iff_eq, Bool.false_eq_true,
      cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ys ih =>
    intro yc n
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (b :: ys)) ++ rest =
        true :: true :: true :: b :: true :: false :: (delimit (bitEncode ys) ++ rest) := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .py), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (b :: ys)) ++ rest) yc [] [] [] []
                  (List.replicate n true) [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .py), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode ys) ++ rest)
                 (false :: true :: b :: true :: true :: true :: yc) [] [] [] []
                 (List.replicate (n + 1) true) [] [] [] [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (false :: true :: b :: true :: true :: true :: yc) (n + 1)]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    · simp only [mk]
      have hrev : (delimit (bitEncode (b :: ys))).reverse =
          (delimit (bitEncode ys)).reverse ++ [false, true, b, true, true, true] := by
        change (true :: true :: true :: b :: true :: false :: delimit (bitEncode ys)).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl
    · simp only [mk]; congr 1; omega

private lemma run_pa (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a rest yc n : List Bool) :
    ∀ t : List Bool,
      (flip bind (N M p eIn eOut).step)^[a.length + 1]
        (some { l := some (.inr .pa), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode a) ++ rest) yc [] [] [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .revA), var := (M.initialState, none, none),
               stk := mk M rest yc [] [] [] [] n [] [] [] [] (a.reverse ++ t) [] [] (fun _ => []) } := by
  induction a with
  | nil =>
    intro t
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_cons, List.tail_cons, Option.some.injEq, beq_iff_eq, Bool.false_eq_true,
      cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b as ih =>
    intro t
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (b :: as)) ++ rest =
        true :: true :: true :: b :: true :: false :: (delimit (bitEncode as) ++ rest) := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .pa), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (b :: as)) ++ rest) yc [] [] [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .pa), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode as) ++ rest) yc [] [] [] [] n [] [] [] [] (b :: t) [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: t)]
    simp [List.reverse_cons, List.append_assoc]

private lemma run_revA (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (rest yc n : List Bool) :
    ∀ t a : List Bool,
      (flip bind (N M p eIn eOut).step)^[t.length + 1]
        (some { l := some (.inr .revA), var := (M.initialState, none, none),
                stk := mk M rest yc [] a [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .pz), var := (M.initialState, none, none),
               stk := mk M rest yc [] (t.reverse ++ a) [] [] n [] [] [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | nil =>
    intro a; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ts ih =>
    intro a; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .revA), var := (M.initialState, none, none),
                stk := mk M rest yc [] a [] [] n [] [] [] [] (b :: ts) [] [] (fun _ => []) }) =
        some { l := some (.inr .revA), var := (M.initialState, none, none),
               stk := mk M rest yc [] (b :: a) [] [] n [] [] [] [] ts [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: a)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_pz (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a n : List Bool) :
    ∀ z t : List Bool,
      (flip bind (N M p eIn eOut).step)^[z.length + 1]
        (some { l := some (.inr .pz), var := (M.initialState, none, none),
                stk := mk M (bitEncode z) yc [] a [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .revZ), var := (M.initialState, none, none),
               stk := mk M [] yc [] a [] [] n [] [] [] [] (z.reverse ++ t) [] [] (fun _ => []) } := by
  intro z; induction z with
  | nil =>
    intro t; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, beq_iff_eq, reduceCtorEq, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b zs ih =>
    intro t; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hcons : bitEncode (b :: zs) = true :: b :: false :: bitEncode zs := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .pz), var := (M.initialState, none, none),
                stk := mk M (bitEncode (b :: zs)) yc [] a [] [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .pz), var := (M.initialState, none, none),
               stk := mk M (bitEncode zs) yc [] a [] [] n [] [] [] [] (b :: t) [] [] (fun _ => []) } := by
      rw [hcons]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: t)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_revZ (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a n : List Bool) :
    ∀ t z : List Bool,
      (flip bind (N M p eIn eOut).step)^[t.length + 1]
        (some { l := some (.inr .revZ), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] n [] [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a (t.reverse ++ z) [] n [] [] [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | nil =>
    intro z; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ts ih =>
    intro z; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .revZ), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] n [] [] [] [] (b :: ts) [] [] (fun _ => []) }) =
        some { l := some (.inr .revZ), var := (M.initialState, none, none),
               stk := mk M [] yc [] a (b :: z) [] n [] [] [] [] ts [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: z)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_hMulMove (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (yc a z : List Bool) (n : ℕ) :
    ∀ k t : ℕ,
      (flip bind (N M p eIn eOut).step)^[k + 1]
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate k true)
                  [] [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) []
                 [] [] [] (List.replicate (k + t) true) [] [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro t; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ k ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate (k + 1) true)
                  [] [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate k true)
                 [] [] [] (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_hMulCopy (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (yc a z : List Bool) (t : ℕ) :
    ∀ n m nt : ℕ,
      (flip bind (N M p eIn eOut).step)^[n + 1]
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                  [] [] [] (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] (List.replicate (n + m) true)
                 [] [] [] (List.replicate t true) (List.replicate (n + nt) true) [] (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    intro m nt; rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ n ih =>
    intro m nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate (n + 1) true) (List.replicate m true)
                  [] [] [] (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate (m + 1) true)
                 [] [] [] (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (m + 1) (nt + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    · simp only [mk]; congr 1; omega
    · simp only [mk]; congr 1; omega

private lemma run_hMulRest (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (yc a z : List Bool) (m t : ℕ) :
    ∀ nt n : ℕ,
      (flip bind (N M p eIn eOut).step)^[nt + 1]
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                  [] [] [] (List.replicate t true) (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate (nt + n) true) (List.replicate m true)
                 [] [] [] (List.replicate t true) [] [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro n; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ nt ih =>
    intro n; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                  [] [] [] (List.replicate t true) (List.replicate (nt + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate (n + 1) true) (List.replicate m true)
                 [] [] [] (List.replicate t true) (List.replicate nt true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (n + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_hMulOuter (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (yc a z : List Bool) (n : ℕ) :
    ∀ t m : ℕ,
      (flip bind (N M p eIn eOut).step)^[t * (2 * n + 3) + 1]
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                  [] [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate (t * n + m) true)
                 [] [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro m; simp only [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro m
    have hsplit : (t + 1) * (2 * n + 3) + 1 = (t * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                  [] [] [] (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) (List.replicate m true)
                 [] [] [] (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, Function.iterate_add_apply]
    have hc := run_hMulCopy M p eIn eOut j yc a z t n m 0
    simp only [List.replicate_zero, Nat.add_zero] at hc
    rw [hc, Function.iterate_add_apply]
    have hr := run_hMulRest M p eIn eOut j yc a z (n + m) t n 0
    simp only [List.replicate_zero, Nat.add_zero] at hr
    rw [hr, ih (n + m)]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; ring

private lemma run_horner (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z : List Bool) (n : ℕ) :
    ∀ r ≤ p.natDegree,
      ∃ sH ≤ (r + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        (flip bind (N M p eIn eOut).step)^[sH]
          (some { l := some (.inr (.hAdd ⟨p.natDegree - r, by omega⟩)), var := (M.initialState, none, none),
                  stk := mk M [] yc [] a z [] (List.replicate n true)
                    (List.replicate (horner p n (p.natDegree - r) * n) true)
                    [] [] [] [] [] [] (fun _ => []) }) =
          some { l := some (.inr .drainN), var := (M.initialState, none, none),
                 stk := mk M [] yc [] a z [] (List.replicate n true)
                   (List.replicate (p.eval n) true)
                   [] [] [] [] [] [] (fun _ => []) } := by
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
    erw [stepAux_pushMany_m]
    simp only [lt_self_iff_false, ↓reduceDIte, TM2.stepAux]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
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
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hAdd ⟨k, by omega⟩)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true)
                  (List.replicate (horner p n k * n) true)
                  [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove ⟨k, hklt⟩)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true)
                 (List.replicate v true)
                 [] [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, hklt, ↓reduceDIte]
      apply congrArg some
      erw [stepAux_pushMany_m]
      simp only [hklt, ↓reduceDIte, TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      rw [← List.replicate_add, hv_eq]
    have h2 := run_hMulMove M p eIn eOut ⟨k, hklt⟩ yc a z n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter M p eIn eOut ⟨k, hklt⟩ yc a z n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (by omega)
    refine ⟨sRest + (v * (2 * n + 3) + 1) + (v + 1) + 1, ?_, ?_⟩
    · have hv_mul : v * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) := Nat.mul_le_mul_right _ hv_le
      nlinarith
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, h2, Function.iterate_add_apply, h3]
      have hfin : (⟨k + 1, Nat.succ_lt_succ hklt⟩ : Fin (p.natDegree + 1)) =
          ⟨p.natDegree - r, by omega⟩ := Fin.ext hk1
      rw [hfin]
      simpa [v, hk1] using hrunRest

private lemma run_drainN (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z m : List Bool) :
    ∀ n : ℕ,
      (flip bind (N M p eIn eOut).step)^[n + 1]
        (some { l := some (.inr .drainN), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate n true) m [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .prepI), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] m (List.replicate 12 true) [] [] [] [] [] (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some
    refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M [] yc [] a z [] [] m [] [] [] [] [] [] (fun _ => []))).trans ?_
    · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    · erw [stepAux_pushMany_ir]
      try dsimp only [TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk]
  | succ n ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .drainN), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] (List.replicate (n + 1) true) m [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] (List.replicate n true) m [] [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_prepI (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z : List Bool) :
    ∀ m ir t : ℕ,
      (flip bind (N M p eIn eOut).step)^[m + 1]
        (some { l := some (.inr .prepI), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] (List.replicate m true) (List.replicate ir true)
                  [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.dOut false)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] [] (List.replicate (6 * m + ir) true)
                 [] [] (List.replicate (m + t) true) [] [] (fun _ => []) } := by
  intro m; induction m with
  | zero =>
    intro ir t; rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ m ih =>
    intro ir t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .prepI), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] (List.replicate (m + 1) true) (List.replicate ir true)
                  [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr .prepI), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] (List.replicate m true) (List.replicate (6 + ir) true)
                 [] [] (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some
      refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M [] yc [] a z [] [] (List.replicate m true)
        (List.replicate ir true) [] [] (List.replicate (t + 1) true) [] [] (fun _ => []))).trans ?_
      · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      · erw [stepAux_pushMany_ir]
        try dsimp only [TM2.stepAux]
        apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
        all_goals try rfl
        simp only [mk]; rw [← List.replicate_add]
    rw [h1, ih (6 + ir) (t + 1)]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    · simp only [mk]; congr 1; omega
    · simp only [mk]; congr 1; omega

private lemma run_restM0 (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z ir : List Bool) :
    ∀ t m : ℕ,
      (flip bind (N M p eIn eOut).step)^[t + 1]
        (some { l := some (.inr (.dOut false)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] (List.replicate m true) ir [] [] (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr .iLoop), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] (List.replicate (t + m) true) ir [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro m; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro m; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.dOut false)), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] (List.replicate m true) ir [] [] (List.replicate (t + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.dOut false)), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] (List.replicate (m + 1) true) ir [] [] (List.replicate t true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (m + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_cpY1 (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a z m ir yes no : List Bool) :
    ∀ yc yt : List Bool,
      (flip bind (N M p eIn eOut).step)^[yc.length + 1]
        (some { l := some (.inr .cpY1), var := (M.initialState, none, none),
                stk := mk M [] yc yt a z [] [] m ir yes no [] [] [] (fun _ => []) }) =
        some { l := some (.inr .cpY2), var := (M.initialState, none, none),
               stk := mk M [] [] (yc.reverse ++ yt) a z [] [] m ir yes no [] [] [] (fun _ => []) } := by
  intro yc; induction yc with
  | nil =>
    intro yt; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ys ih =>
    intro yt; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .cpY1), var := (M.initialState, none, none),
                stk := mk M [] (b :: ys) yt a z [] [] m ir yes no [] [] [] (fun _ => []) }) =
        some { l := some (.inr .cpY1), var := (M.initialState, none, none),
               stk := mk M [] ys (b :: yt) a z [] [] m ir yes no [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: yt)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_cpY2 (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a z m ir yes no : List Bool) :
    ∀ yt yc ac : List Bool,
      (flip bind (N M p eIn eOut).step)^[yt.length + 1]
        (some { l := some (.inr .cpY2), var := (M.initialState, none, none),
                stk := mk M [] yc yt a z [] [] m ir yes no [] [] ac (fun _ => []) }) =
        some { l := some (.inr .zip), var := (M.initialState, none, none),
               stk := mk M [] (yt.reverse ++ yc) [] a z [] [] m ir yes no [] [] (yt.reverse ++ ac) (fun _ => []) } := by
  intro yt; induction yt with
  | nil =>
    intro yc ac; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ys ih =>
    intro yc ac; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .cpY2), var := (M.initialState, none, none),
                stk := mk M [] yc (b :: ys) a z [] [] m ir yes no [] [] ac (fun _ => []) }) =
        some { l := some (.inr .cpY2), var := (M.initialState, none, none),
               stk := mk M [] (b :: yc) ys a z [] [] m ir yes no [] [] (b :: ac) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: yc) (b :: ac)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_zip (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc ir yes no : List Bool) :
    ∀ (m : ℕ) (a z zt : List Bool) (t : ℕ) (ac : List Bool),
      (flip bind (N M p eIn eOut).step)^[m + 1]
        (some { l := some (.inr .zip), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z zt [] (List.replicate m true) ir yes no
                  (List.replicate t true) [] ac (fun _ => []) }) =
        some { l := some (.inr .restM), var := (M.initialState, none, none),
               stk := mk M [] yc [] (a.drop m) (z.drop m) ((z.take m).reverse ++ zt) [] [] ir yes no
                 (List.replicate (m + t) true) [] ((bitEncode (xorPad m a z)).reverse ++ ac) (fun _ => []) } := by
  intro m; induction m with
  | zero =>
    intro a z zt t ac
    rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode (xorPad 0 a z) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ m ih =>
    intro a z zt t ac
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    cases z with
    | nil =>
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .zip), var := (M.initialState, none, none),
                  stk := mk M [] yc [] a [] zt [] (List.replicate (m + 1) true) ir yes no
                    (List.replicate t true) [] ac (fun _ => []) }) =
          some { l := some (.inr .zip), var := (M.initialState, none, none),
                 stk := mk M [] yc [] a.tail [] zt [] (List.replicate m true) ir yes no
                   (List.replicate (t + 1) true) []
                   (false :: xor (a.head?.getD false) false :: true :: ac) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.replicate_succ, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
          Option.isSome_some, Option.isSome_none, cond_true, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      rw [h1, ih a.tail [] zt (t + 1) (false :: xor (a.head?.getD false) false :: true :: ac)]
      congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals try rfl
      · simp only [mk]; cases a <;> simp
      · simp only [mk, List.drop_nil]
      · simp only [mk, List.take_nil, List.reverse_nil, List.nil_append]
      · simp only [mk]; congr 1; omega
      · simp only [mk]
        change (bitEncode (xorPad m a.tail [])).reverse ++
            (false :: xor (a.head?.getD false) false :: true :: ac) =
          (true :: xor (a.head?.getD false) false :: false :: bitEncode (xorPad m a.tail [])).reverse ++ ac
        simp [List.reverse_cons, List.append_assoc]
    | cons z0 zs =>
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .zip), var := (M.initialState, none, none),
                  stk := mk M [] yc [] a (z0 :: zs) zt [] (List.replicate (m + 1) true) ir yes no
                    (List.replicate t true) [] ac (fun _ => []) }) =
          some { l := some (.inr .zip), var := (M.initialState, none, none),
                 stk := mk M [] yc [] a.tail zs (z0 :: zt) [] (List.replicate m true) ir yes no
                   (List.replicate (t + 1) true) []
                   (false :: xor (a.head?.getD false) z0 :: true :: ac) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      rw [h1, ih a.tail zs (z0 :: zt) (t + 1) (false :: xor (a.head?.getD false) z0 :: true :: ac)]
      congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals try rfl
      · simp only [mk]; cases a <;> simp
      · simp only [mk]; simp [List.reverse_cons, List.append_assoc]
      · simp only [mk]; congr 1; omega
      · simp only [mk]
        change (bitEncode (xorPad m a.tail zs)).reverse ++
            (false :: xor (a.head?.getD false) z0 :: true :: ac) =
          (true :: xor (a.head?.getD false) z0 :: false :: bitEncode (xorPad m a.tail zs)).reverse ++ ac
        simp [List.reverse_cons, List.append_assoc]

private lemma run_restM (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z zt ir yes no ac : List Bool) :
    ∀ t m : ℕ,
      (flip bind (N M p eIn eOut).step)^[t + 1]
        (some { l := some (.inr .restM), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z zt [] (List.replicate m true) ir yes no
                  (List.replicate t true) [] ac (fun _ => []) }) =
        some { l := some (.inr .restZ), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z zt [] (List.replicate (t + m) true) ir yes no
                 [] [] ac (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro m; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ t ih =>
    intro m; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .restM), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z zt [] (List.replicate m true) ir yes no
                  (List.replicate (t + 1) true) [] ac (fun _ => []) }) =
        some { l := some (.inr .restM), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z zt [] (List.replicate (m + 1) true) ir yes no
                 (List.replicate t true) [] ac (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (m + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_restZ (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a m ir yes no ac : List Bool) :
    ∀ zt z : List Bool,
      (flip bind (N M p eIn eOut).step)^[zt.length + 1]
        (some { l := some (.inr .restZ), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z zt [] m ir yes no [] [] ac (fun _ => []) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none, none),
               stk := mk M [] yc [] a (zt.reverse ++ z) [] [] m ir yes no [] [] ac (fun _ => []) } := by
  intro zt; induction zt with
  | nil =>
    intro z; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b zs ih =>
    intro z; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .restZ), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z (b :: zs) [] m ir yes no [] [] ac (fun _ => []) }) =
        some { l := some (.inr .restZ), var := (M.initialState, none, none),
               stk := mk M [] yc [] a (b :: z) zs [] m ir yes no [] [] ac (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (b :: z)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_mvM (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z m ir yes no : List Bool) :
    ∀ (ac : List Bool) (d : List (M.Γ M.k₀)),
      (flip bind (N M p eIn eOut).step)^[ac.length + 1]
        (some { l := some (.inr .mvM), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] m ir yes no [] [] ac
                  (update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ d) }) =
        some { l := some (.inl M.main), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] m ir yes no [] [] []
                 (update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ (ac.reverse.map eIn.symm ++ d)) } := by
  intro ac; induction ac with
  | nil =>
    intro d; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b bs ih =>
    intro d; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .mvM), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] m ir yes no [] [] (b :: bs)
                  (update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ d) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none, none),
               stk := mk M [] yc [] a z [] [] m ir yes no [] [] bs
                 (update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ (eIn.symm b :: d)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
      all_goals try simp [mk, update]
      by_cases hs : s = M.k₀
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
    rw [h1, ih (eIn.symm b :: d)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private lemma step_afterM (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z m ir : List Bool) (yes no : ℕ) (res : Bool) :
    flip bind (N M p eIn eOut).step
      (some (lC M p yc [] a z [] [] m ir (List.replicate yes true) (List.replicate no true) [] [] []
        (haltList M [eOut.symm res]))) =
      some { l := some (.inr .iLoop), var := (M.initialState, none, none),
             stk := mk M [] yc [] a z [] [] m ir
               (List.replicate (if res then yes + 1 else yes) true)
               (List.replicate (if res then no else no + 1) true)
               [] [] [] (fun _ => []) } := by
  have hl : (haltList M [eOut.symm res]).l = none := rfl
  have hstk : (haltList M [eOut.symm res]).stk M.k₁ = [eOut.symm res] := by simp [haltList]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC]
  rw [hl]
  dsimp only [N, prg, TM2.stepAux, mk]
  rw [hstk]
  cases res with
  | true =>
    simp only [List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
      beq_self_eq_true, cond_true, ite_true]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    all_goals try simp [mk, update, List.replicate_succ]
    by_cases hs : s = M.k₁
    · subst hs; simp [mk, update]
    · simp [mk, update, hs, haltList]
  | false =>
    simp only [List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
      Option.some.injEq, beq_iff_eq, Bool.false_eq_true, cond_false, ite_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
    all_goals try simp [mk, update, List.replicate_succ]
    by_cases hs : s = M.k₁
    · subst hs; simp [mk, update]
    · simp [mk, update, hs, haltList]

private lemma run_cmpVote (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z m : List Bool) :
    ∀ yes no : ℕ,
      ∃ sC ≤ yes + 1, ∃ y' n' : ℕ,
        y' ≤ yes ∧ n' ≤ no ∧
        (flip bind (N M p eIn eOut).step)^[sC]
          (some { l := some (.inr .cmpVote), var := (M.initialState, none, none),
                  stk := mk M [] yc [] a z [] [] m []
                    (List.replicate yes true) (List.replicate no true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dY), var := (M.initialState, none, none),
                 stk := mk M [] yc [] a z [] [] m []
                   (List.replicate y' true) (List.replicate n' true) [] [] [decide (no < yes)] (fun _ => []) } := by
  intro yes; induction yes with
  | zero =>
    intro no
    refine ⟨1, le_rfl, 0, no, le_rfl, le_rfl, ?_⟩
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      Nat.not_lt_zero, decide_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ yes ih =>
    intro no
    cases no with
    | zero =>
      refine ⟨1, by omega, yes, 0, by omega, le_rfl, ?_⟩
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil,
        List.tail_cons, List.tail_nil, Option.isSome_some, Option.isSome_none,
        cond_true, cond_false, Nat.zero_lt_succ, decide_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | succ no =>
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .cmpVote), var := (M.initialState, none, none),
                  stk := mk M [] yc [] a z [] [] m []
                    (List.replicate (yes + 1) true) (List.replicate (no + 1) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpVote), var := (M.initialState, none, none),
                 stk := mk M [] yc [] a z [] [] m []
                   (List.replicate yes true) (List.replicate no true) [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      obtain ⟨sR, hsR, y', n', hy', hn', hrunR⟩ := ih no
      refine ⟨sR + 1, by omega, y', n', by omega, by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one, h1]
      simpa [Nat.succ_lt_succ_iff] using hrunR

private lemma run_drain (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc a z m yes no : List Bool) (res : Bool) :
    ∃ sD ≤ yc.length + a.length + z.length + m.length + yes.length + no.length + 6,
      (flip bind (N M p eIn eOut).step)^[sD]
        (some { l := some (.inr .dY), var := (M.initialState, none, none),
                stk := mk M [] yc [] a z [] [] m [] yes no [] [] [res] (fun _ => []) }) =
        some (haltList (N M p eIn eOut) [eOut.symm res]) := by
  have hY : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dY), var := (M.initialState, none, none),
                stk := mk M [] l [] a z [] [] m [] yes no [] [] [res] (fun _ => []) }) =
        some { l := some (.inr .dA), var := (M.initialState, none, none),
               stk := mk M [] [] [] a z [] [] m [] yes no [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dY), var := (M.initialState, none, none),
                  stk := mk M [] (b :: bs) [] a z [] [] m [] yes no [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dY), var := (M.initialState, none, none),
                 stk := mk M [] bs [] a z [] [] m [] yes no [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  have hA : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dA), var := (M.initialState, none, none),
                stk := mk M [] [] [] l z [] [] m [] yes no [] [] [res] (fun _ => []) }) =
        some { l := some (.inr .dZ), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] z [] [] m [] yes no [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dA), var := (M.initialState, none, none),
                  stk := mk M [] [] [] (b :: bs) z [] [] m [] yes no [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dA), var := (M.initialState, none, none),
                 stk := mk M [] [] [] bs z [] [] m [] yes no [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  have hZ : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dZ), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] l [] [] m [] yes no [] [] [res] (fun _ => []) }) =
        some { l := some (.inr .dM), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] [] [] [] m [] yes no [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dZ), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] (b :: bs) [] [] m [] yes no [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dZ), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] bs [] [] m [] yes no [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  have hM : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dM), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] [] [] [] l [] yes no [] [] [res] (fun _ => []) }) =
        some { l := some (.inr .dYes), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] [] [] [] [] [] yes no [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dM), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] (b :: bs) [] yes no [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dM), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] bs [] yes no [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  have hYes : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dYes), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] [] [] [] [] [] l no [] [] [res] (fun _ => []) }) =
        some { l := some (.inr .dNo), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] [] [] [] [] [] [] no [] [] [res] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dYes), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] (b :: bs) no [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dYes), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] bs no [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  have hNo : ∀ l : List Bool,
      (flip bind (N M p eIn eOut).step)^[l.length + 1]
        (some { l := some (.inr .dNo), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] [] [] [] [] [] [] l [] [] [res] (fun _ => []) }) =
        some (haltList (N M p eIn eOut) [eOut.symm res]) := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, haltList]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.isSome_none,
        Option.getD_some, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
      all_goals try simp [mk, update]
      by_cases hs : s = M.k₁
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dNo), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] (b :: bs) [] [] [res] (fun _ => []) }) =
          some { l := some (.inr .dNo), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] bs [] [] [res] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih
  refine ⟨(no.length + 1) + (yes.length + 1) + (m.length + 1) + (z.length + 1) +
      (a.length + 1) + (yc.length + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, hY yc, Function.iterate_add_apply, hA a,
    Function.iterate_add_apply, hZ z, Function.iterate_add_apply, hM m,
    Function.iterate_add_apply, hYes yes, hNo no]

private lemma filter_range_succ_add (f : ℕ → Bool) (r : ℕ) :
    ((List.range (r + 1)).filter f).length =
      (if f 0 then 1 else 0) + ((List.range r).filter fun i => f (i + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons]
  cases hf : f 0 <;> simp [List.filter_map, Function.comp_def, Nat.add_comm]

private lemma run_iLoop (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (y z : List Bool) (m : ℕ) :
    ∀ (r : ℕ) (a : List Bool) (yes no : ℕ),
      let yc := (delimit (bitEncode y)).reverse
      let B := 3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)
      ∃ sL ≤ r * B + 1,
        (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[sL]
          (some { l := some (.inr .iLoop), var := (M.tm.initialState, none, none),
                  stk := mk M.tm [] yc [] a z [] [] (List.replicate m true) (List.replicate r true)
                    (List.replicate yes true) (List.replicate no true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpVote), var := (M.tm.initialState, none, none),
                 stk := mk M.tm [] yc [] (a.drop (r * m)) z [] [] (List.replicate m true) []
                   (List.replicate (yes + ((List.range r).filter fun i => R (y, xorPad m (a.drop (i * m)) z)).length) true)
                   (List.replicate (no + (r - ((List.range r).filter fun i => R (y, xorPad m (a.drop (i * m)) z)).length)) true)
                   [] [] [] (fun _ => []) } := by
  intro r; induction r with
  | zero =>
    intro a yes no
    refine ⟨1, by omega, ?_⟩
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      Nat.zero_mul, List.drop_zero, List.range_zero, List.filter_nil, List.length_nil,
      Nat.add_zero, Nat.sub_self]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ r ih =>
    intro a yes no
    set yc := (delimit (bitEncode y)).reverse
    set res := R (y, xorPad m a z)
    have h1 : flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step
        (some { l := some (.inr .iLoop), var := (M.tm.initialState, none, none),
                stk := mk M.tm [] yc [] a z [] [] (List.replicate m true) (List.replicate (r + 1) true)
                  (List.replicate yes true) (List.replicate no true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .cpY1), var := (M.tm.initialState, none, none),
               stk := mk M.tm [] yc [] a z [] [] (List.replicate m true) (List.replicate r true)
                 (List.replicate yes true) (List.replicate no true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have hc1 := run_cpY1 M.tm p M.inputAlphabet M.outputAlphabet a z (List.replicate m true)
      (List.replicate r true) (List.replicate yes true) (List.replicate no true) yc []
    simp only [List.append_nil] at hc1
    have hc2 := run_cpY2 M.tm p M.inputAlphabet M.outputAlphabet a z (List.replicate m true)
      (List.replicate r true) (List.replicate yes true) (List.replicate no true) yc.reverse [] []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hc2
    have hzip := run_zip M.tm p M.inputAlphabet M.outputAlphabet yc (List.replicate r true)
      (List.replicate yes true) (List.replicate no true) m a z [] 0 yc
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at hzip
    have hrm := run_restM M.tm p M.inputAlphabet M.outputAlphabet yc (a.drop m) (z.drop m)
      (z.take m).reverse (List.replicate r true) (List.replicate yes true) (List.replicate no true)
      ((bitEncode (xorPad m a z)).reverse ++ yc) m 0
    simp only [List.replicate_zero, Nat.add_zero] at hrm
    have hrz := run_restZ M.tm p M.inputAlphabet M.outputAlphabet yc (a.drop m)
      (List.replicate m true) (List.replicate r true) (List.replicate yes true) (List.replicate no true)
      ((bitEncode (xorPad m a z)).reverse ++ yc) (z.take m).reverse (z.drop m)
    simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at hrz
    have harg_rev : ((bitEncode (xorPad m a z)).reverse ++ yc).reverse =
        bitEncode (y, xorPad m a z) := by
      change ((bitEncode (xorPad m a z)).reverse ++ (delimit (bitEncode y)).reverse).reverse =
        delimit (bitEncode y) ++ bitEncode (xorPad m a z)
      rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]
    have hupd0 : update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] = fun _ => [] := by
      funext k; by_cases hk : k = M.tm.k₀
      · subst hk; simp [update]
      · simp [update, hk]
    have hmv := run_mvM M.tm p M.inputAlphabet M.outputAlphabet yc (a.drop m) z
      (List.replicate m true) (List.replicate r true) (List.replicate yes true) (List.replicate no true)
      ((bitEncode (xorPad m a z)).reverse ++ yc) []
    rw [hupd0, harg_rev] at hmv
    simp only [List.append_nil] at hmv
    obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun (y, xorPad m a z)
    change sM ≤ M.time.eval (bitEncode (y, xorPad m a z)).length at hsM
    have harg_len : (bitEncode (y, xorPad m a z)).length = 6 * y.length + 3 * m + 1 := by
      change (delimit (bitEncode y) ++ bitEncode (xorPad m a z)).length = _
      rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list, len_xorPad]
      omega
    rw [harg_len] at hsM
    have hrunMN := iter_lC M.tm p M.inputAlphabet M.outputAlphabet yc [] (a.drop m) z [] []
      (List.replicate m true) (List.replicate r true) (List.replicate yes true)
      (List.replicate no true) [] [] [] sM _ _ hrunM
    have hafter := step_afterM M.tm p M.inputAlphabet M.outputAlphabet yc (a.drop m) z
      (List.replicate m true) (List.replicate r true) yes no res
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (a.drop m) (if res then yes + 1 else yes) (if res then no else no + 1)
    set acLen := ((bitEncode (xorPad m a z)).reverse ++ yc).length
    have hacLen : acLen = yc.length + 3 * m := by
      simp only [acLen, List.length_append, List.length_reverse, len_bitEncode_list, len_xorPad]; omega
    have htake : (z.take m).length ≤ z.length := by simp
    refine ⟨sRest + 1 + sM + (acLen + 1) + ((z.take m).length + 1) + (m + 1) +
        (m + 1) + (yc.length + 1) + (yc.length + 1) + 1, ?_, ?_⟩
    · have : (r + 1) * (3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)) =
          r * (3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)) +
          (3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)) := by ring
      omega
    · have hinitM :
          ({ l := some (.inl M.tm.main), var := (M.tm.initialState, none, none),
             stk := mk M.tm [] yc [] (a.drop m) z [] [] (List.replicate m true) (List.replicate r true)
               (List.replicate yes true) (List.replicate no true) [] [] []
               (update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀
                 ((bitEncode (y, xorPad m a z)).map M.inputAlphabet.symm)) } :
            TM2.Cfg (G M.tm) (M.tm.Λ ⊕ Ph p) (M.tm.σ × Option Bool × Option Bool)) =
          lC M.tm p yc [] (a.drop m) z [] [] (List.replicate m true) (List.replicate r true)
            (List.replicate yes true) (List.replicate no true) [] [] []
            (initList M.tm ((bitEncode (y, xorPad m a z)).map M.inputAlphabet.invFun)) := by
        apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | k
        all_goals try rfl
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [mk, update, initList]
        · simp [mk, update, initList, hk]
      rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, hc1, Function.iterate_add_apply, hc2,
        Function.iterate_add_apply, hzip, Function.iterate_add_apply, hrm,
        Function.iterate_add_apply, hrz, Function.iterate_add_apply, hmv,
        Function.iterate_add_apply]
      erw [hinitM, hrunMN]
      erw [Function.iterate_add_apply, Function.iterate_one]
      have hhalt : List.map M.outputAlphabet.invFun (bitEncode (R (y, xorPad m a z))) =
          [M.outputAlphabet.symm res] := rfl
      rw [hhalt]
      refine (congrArg ((flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[sRest]) hafter).trans ?_
      rw [hrunRest]
      congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals try rfl
      · simp only [mk, List.drop_drop]
        congr 1; ring
      · simp only [mk]; congr 1
        rw [filter_range_succ_add (fun i => R (y, xorPad m (a.drop (i * m)) z)) r]
        have htail : ((List.range r).filter fun i => R (y, xorPad m (a.drop ((i + 1) * m)) z)).length =
            ((List.range r).filter fun i => R (y, xorPad m ((a.drop m).drop (i * m)) z)).length := by
          congr 2; funext i
          rw [List.drop_drop, show m + i * m = (i + 1) * m by ring]
        rw [htail]
        simp only [Nat.zero_mul, List.drop_zero]
        cases hres : R (y, xorPad m a z) <;>
          simp only [res, hres, ↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;> omega
      · simp only [mk]; congr 1
        rw [filter_range_succ_add (fun i => R (y, xorPad m (a.drop (i * m)) z)) r]
        have htail : ((List.range r).filter fun i => R (y, xorPad m (a.drop ((i + 1) * m)) z)).length =
            ((List.range r).filter fun i => R (y, xorPad m ((a.drop m).drop (i * m)) z)).length := by
          congr 2; funext i
          rw [List.drop_drop, show m + i * m = (i + 1) * m by ring]
        rw [htail]
        have hle : ((List.range r).filter fun i => R (y, xorPad m ((a.drop m).drop (i * m)) z)).length ≤ r := by
          exact le_trans (List.length_filter_le _ _) (by simp)
        simp only [Nat.zero_mul, List.drop_zero]
        cases hres : R (y, xorPad m a z) <;>
          simp only [res, hres, ↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;> omega

private lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem isPolyTime_voteFun (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : IsPolyTime R) : IsPolyTime (voteFun p R) := by
  obtain ⟨M⟩ := hR
  let M' := N M.tm p M.inputAlphabet M.outputAlphabet
  let Q1 : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let Q2 : Polynomial ℕ := M.time.comp (6 * Polynomial.X + 3 * Q1 + 1)
  let Ptot : Polynomial ℕ :=
    (6 * Q1 + 12) * (18 * Polynomial.X + 7 * Q1 + Polynomial.X + 20 + Q2) +
    Polynomial.C (p.natDegree + 1) * (Q1 * (2 * Polynomial.X + 4) + 3) +
    30 * Polynomial.X + 20 * Q1 + 50
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := Ptot
    outputsFun := fun yaz => ?_
  }⟩
  rcases yaz with ⟨y, a, z⟩
  set m := p.eval y.length
  set k := 6 * (m + 2)
  set yc := (delimit (bitEncode y)).reverse
  set yes := ((List.range k).filter fun i => R (y, xorPad m (a.drop (i * m)) z)).length
  have hyes_le : yes ≤ k := le_trans (List.length_filter_le _ _) (by simp)
  have hL : (bitEncode (y, a, z)).length = 6 * y.length + 6 * a.length + 3 * z.length + 2 := by
    change (delimit (bitEncode y) ++ (delimit (bitEncode a) ++ bitEncode z)).length = _
    rw [List.length_append, List.length_append, len_delimit, len_delimit,
      len_bitEncode_list, len_bitEncode_list, len_bitEncode_list]
    omega
  have hyL : y.length ≤ (bitEncode (y, a, z)).length := by omega
  have haL : a.length ≤ (bitEncode (y, a, z)).length := by omega
  have hzL : z.length ≤ (bitEncode (y, a, z)).length := by omega
  have hyc_len : yc.length = 6 * y.length + 1 := by
    simp only [yc, List.length_reverse, len_delimit, len_bitEncode_list]; omega
  have hm_le : m ≤ p.eval (y.length + 1) := poly_mono p (Nat.le_succ _)
  have hQ1 : p.eval (y.length + 1) ≤ Q1.eval (bitEncode (y, a, z)).length := by
    simp only [Q1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_mono p (by omega)
  have hQ2 : M.time.eval (6 * y.length + 3 * m + 1) ≤ Q2.eval (bitEncode (y, a, z)).length := by
    simp only [Q2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    exact poly_mono M.time (by omega)
  have hinit : initList M' (bitEncode (y, a, z)) =
      { l := some (.inr .py), var := (M.tm.initialState, none, none),
        stk := mk M.tm (delimit (bitEncode y) ++ (delimit (bitEncode a) ++ bitEncode z))
          [] [] [] [] [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  have hpy := run_py M.tm p M.inputAlphabet M.outputAlphabet y (delimit (bitEncode a) ++ bitEncode z) [] 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hpy
  have hpa := run_pa M.tm p M.inputAlphabet M.outputAlphabet a (bitEncode z) yc (List.replicate y.length true) []
  simp only [List.append_nil] at hpa
  have hra := run_revA M.tm p M.inputAlphabet M.outputAlphabet (bitEncode z) yc (List.replicate y.length true) a.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hra
  have hpz := run_pz M.tm p M.inputAlphabet M.outputAlphabet yc a (List.replicate y.length true) z []
  simp only [List.append_nil] at hpz
  have hrz := run_revZ M.tm p M.inputAlphabet M.outputAlphabet yc a (List.replicate y.length true) z.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrz
  have h_ex : ∃ s ≤ Ptot.eval (bitEncode (y, a, z)).length,
      (flip bind M'.step)^[s] (some (initList M' (bitEncode (y, a, z)))) =
        some (haltList M' [M.outputAlphabet.symm (voteFun p R (y, a, z))]) := by
    obtain ⟨sH, hsH, hrunH⟩ := run_horner M.tm p M.inputAlphabet M.outputAlphabet yc a z y.length p.natDegree le_rfl
    have hfin0 : (⟨p.natDegree - p.natDegree, by omega⟩ : Fin (p.natDegree + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (Nat.sub_self _)
    rw [hfin0] at hrunH
    simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at hrunH
    have hdn := run_drainN M.tm p M.inputAlphabet M.outputAlphabet yc a z (List.replicate m true) y.length
    have hpi := run_prepI M.tm p M.inputAlphabet M.outputAlphabet yc a z m 12 0
    simp only [List.replicate_zero, Nat.add_zero] at hpi
    have hrm0 := run_restM0 M.tm p M.inputAlphabet M.outputAlphabet yc a z (List.replicate (6 * m + 12) true) m 0
    simp only [List.replicate_zero, Nat.add_zero] at hrm0
    obtain ⟨sL, hsL, hrunL⟩ := run_iLoop p R M y z m k a 0 0
    simp only [List.replicate_zero, Nat.zero_add] at hrunL
    obtain ⟨sC, hsC, y', n', hy', hn', hrunC⟩ := run_cmpVote M.tm p M.inputAlphabet M.outputAlphabet
      yc (a.drop (k * m)) z (List.replicate m true) yes (k - yes)
    have hvote_eq : decide (k - yes < yes) = voteFun p R (y, a, z) := by
      simp only [voteFun, m, k, yes]
      congr 1; apply propext; omega
    rw [hvote_eq] at hrunC
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm p M.inputAlphabet M.outputAlphabet
      yc (a.drop (k * m)) z (List.replicate m true) (List.replicate y' true) (List.replicate n' true)
      (voteFun p R (y, a, z))
    refine ⟨sD + sC + sL + (m + 1) + (m + 1) + (y.length + 1) + sH +
        (z.length + 1) + (z.length + 1) + (a.length + 1) + (a.length + 1) + (y.length + 1), ?_, ?_⟩
    · have hdrop : (a.drop (k * m)).length ≤ a.length := by simp
      simp only [List.length_replicate] at hsD
      have hPtot : Ptot.eval (bitEncode (y, a, z)).length =
          (6 * Q1.eval (bitEncode (y, a, z)).length + 12) *
            (18 * (bitEncode (y, a, z)).length + 7 * Q1.eval (bitEncode (y, a, z)).length +
              (bitEncode (y, a, z)).length + 20 + Q2.eval (bitEncode (y, a, z)).length) +
          (p.natDegree + 1) * (Q1.eval (bitEncode (y, a, z)).length * (2 * (bitEncode (y, a, z)).length + 4) + 3) +
          30 * (bitEncode (y, a, z)).length + 20 * Q1.eval (bitEncode (y, a, z)).length + 50 := by
        simp only [Ptot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [hPtot]
      have hL_bound : k * (3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)) ≤
          (6 * Q1.eval (bitEncode (y, a, z)).length + 12) *
            (18 * (bitEncode (y, a, z)).length + 7 * Q1.eval (bitEncode (y, a, z)).length +
              (bitEncode (y, a, z)).length + 20 + Q2.eval (bitEncode (y, a, z)).length) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hH_bound : (p.natDegree + 1) * (p.eval (y.length + 1) * (2 * y.length + 4) + 3) ≤
          (p.natDegree + 1) * (Q1.eval (bitEncode (y, a, z)).length * (2 * (bitEncode (y, a, z)).length + 4) + 3) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hQ1 (by omega)) 3)
      change sL ≤ k * (3 * yc.length + 7 * m + z.length + 12 + M.time.eval (6 * y.length + 3 * m + 1)) + 1 at hsL
      omega
    · rw [hinit, Function.iterate_add_apply, hpy, Function.iterate_add_apply, hpa,
        Function.iterate_add_apply, hra, Function.iterate_add_apply, hpz,
        Function.iterate_add_apply, hrz, Function.iterate_add_apply, hrunH,
        Function.iterate_add_apply, hdn, Function.iterate_add_apply, hpi,
        Function.iterate_add_apply, hrm0]
      have hk_eq : 6 * m + 12 = k := by omega
      rw [hk_eq, Function.iterate_add_apply, hrunL, Function.iterate_add_apply, hrunC]
      simpa using hrunD
  refine ⟨⟨Classical.choose h_ex, ?_⟩, (Classical.choose_spec h_ex).1⟩
  have hspec := (Classical.choose_spec h_ex).2
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode (y, a, z)) = bitEncode (y, a, z) :=
    List.map_id _
  exact (congrArg (fun l : List Bool =>
    (flip bind M'.step)^[Classical.choose h_ex] (some (initList M' l))) hin).trans hspec

private lemma xorPad_ofFn {m : ℕ} (a b : Fin m → Bool) (rest : List Bool) :
    xorPad m (List.ofFn a ++ rest) (List.ofFn b) = List.ofFn fun j : Fin m => xor (a j) (b j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.cons_append, xorPad]
    simp only [List.head?_cons, List.tail_cons, Option.getD_some]
    congr 1
    exact ih (fun j => a j.succ) (fun j => b j.succ)

private lemma drop_flatten_ofFn {k m : ℕ} (s : Fin k → Fin m → Bool) :
    ∀ (i : Fin k),
      ∃ rest : List Bool,
        ((List.ofFn fun idx : Fin k => List.ofFn (s idx)).flatten).drop (i.val * m) =
          List.ofFn (s i) ++ rest := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro i
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · refine ⟨(List.ofFn fun idx : Fin k => List.ofFn (s idx.succ)).flatten, by simp⟩
    · intro j
      have hmul : j.succ.val * m = (List.ofFn (s 0)).length + j.val * m := by
        simp [Fin.val_succ]; ring
      rw [hmul, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih (fun idx => s idx.succ) j

private lemma filter_range_eq_finset_card {k : ℕ} (f : Fin k → Bool) :
    ((List.range k).filter fun i => if h : i < k then f ⟨i, h⟩ else false).length =
      (Finset.univ.filter fun i : Fin k => f i = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
    have hsub : (List.range k).filter (fun i => if h : i < k + 1 then f ⟨i, h⟩ else false) =
        (List.range k).filter (fun i => if h : i < k then f (Fin.castSucc ⟨i, h⟩) else false) := by
      refine List.filter_congr fun i hi => ?_
      have hik : i < k := List.mem_range.mp hi
      have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
      simp [hik, hik1, Fin.castSucc]
    rw [hsub, ih (fun i => f i.castSucc)]
    have hcard : (Finset.univ.filter fun i : Fin (k + 1) => f i = true).card =
        (Finset.univ.filter fun i : Fin k => f i.castSucc = true).card +
          if f (Fin.last k) = true then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    rw [hcard]
    have hlt : k < k + 1 := Nat.lt_succ_self k
    simp only [hlt, ↓reduceDIte]
    have hlast : (⟨k, hlt⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hlast]
    cases hf : f (Fin.last k) <;> simp [hf]

end OMA.PeqBPPR5H2R1H2R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1.H2 := by
  intro p R hR
  refine ⟨OMA.PeqBPPR5H2R1H2R1H2.voteFun p R, OMA.PeqBPPR5H2R1H2R1H2.isPolyTime_voteFun p R hR, ?_⟩
  intro n y m k s z
  simp only [OMA.PeqBPPR5H2R1H2R1H2.voteFun, List.length_ofFn]
  change decide (k < 2 * ((List.range k).filter fun i =>
      R (List.ofFn y, OMA.PeqBPPR5H2R1H2R1H2.xorPad m
        (((List.ofFn fun idx => List.ofFn (s idx)).flatten).drop (i * m)) (List.ofFn z))).length) =
    decide (k < 2 * (Finset.univ.filter fun i : Fin k =>
      R (List.ofFn y, List.ofFn fun j => xor (s i j) (z j)) = true).card)
  congr 3
  have hcongr : (List.range k).filter (fun i =>
      R (List.ofFn y, OMA.PeqBPPR5H2R1H2R1H2.xorPad m
        (((List.ofFn fun idx => List.ofFn (s idx)).flatten).drop (i * m)) (List.ofFn z))) =
      (List.range k).filter (fun i =>
        if h : i < k then R (List.ofFn y, List.ofFn fun j => xor (s ⟨i, h⟩ j) (z j)) else false) := by
    refine List.filter_congr fun i hi => ?_
    have hik : i < k := List.mem_range.mp hi
    simp only [hik, ↓reduceDIte]
    obtain ⟨rest, hrest⟩ := OMA.PeqBPPR5H2R1H2R1H2.drop_flatten_ofFn s ⟨i, hik⟩
    rw [hrest, OMA.PeqBPPR5H2R1H2R1H2.xorPad_ofFn]
  rw [hcongr]
  exact OMA.PeqBPPR5H2R1H2R1H2.filter_range_eq_finset_card
    (fun i => R (List.ofFn y, List.ofFn fun j => xor (s i j) (z j)))
