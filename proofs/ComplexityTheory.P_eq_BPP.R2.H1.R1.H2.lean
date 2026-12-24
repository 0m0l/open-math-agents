import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H1_R1

-- Step ComplexityTheory.P_eq_BPP.R2.H1.R1.H2: polynomial time for the Lautemann shift test.
-- Adapted to this reduction by @drdedge. Original proof and credit below.
-- Reused by lts-wiki: OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1.H2 states the same proposition as OMA.R_ComplexityTheory_P_eq_BPP_R4_H2_R1.H2,
-- solved in proofs/ComplexityTheory.P_eq_BPP.R4.H2.R1.H2.lean (LTS 8824649). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/ComplexityTheory.P_eq_BPP.R4.H2.R1.H2.lean (via LTS Wiki)

-- Step ComplexityTheory.P_eq_BPP.R4.H2.R1.H2: Lautemann shift test is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PeqBPPR4H2R1H2

private inductive Aux
  | inp | xCopy | xTmp | sRev | sRem | rRev | rBuf | rTmp
  | nStk | kStk | kSave | kTmp | jRem | tmp | nTmp | acc
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .xCopy, .xTmp, .sRev, .sRem, .rRev, .rBuf, .rTmp,
    .nStk, .kStk, .kSave, .kTmp, .jRem, .tmp, .nTmp, .acc},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p : Polynomial ℕ)
  | px | ps | pr | revS | revR
  | hAdd (j : Fin (p.natDegree + 1))
  | hMulMove (j : Fin p.natDegree)
  | hMulOuter (j : Fin p.natDegree)
  | hMulCopy (j : Fin p.natDegree)
  | hMulRest (j : Fin p.natDegree)
  | drainN | prepK | jLoop | copyX1 | copyX2 | zip | restK | restR | mvM | afterM
  | dInp | dX | dS | dSR | dR | dRB | dN | dK | dJ | dAcc (res : Bool)
  deriving DecidableEq

private def phEquiv (p : Polynomial ℕ) :
    Ph p ≃ Fin 26 ⊕ Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree) where
  toFun
    | .px => .inl 0
    | .ps => .inl 1
    | .pr => .inl 2
    | .revS => .inl 3
    | .revR => .inl 4
    | .drainN => .inl 5
    | .prepK => .inl 6
    | .jLoop => .inl 7
    | .copyX1 => .inl 8
    | .copyX2 => .inl 9
    | .zip => .inl 10
    | .restK => .inl 11
    | .restR => .inl 12
    | .mvM => .inl 13
    | .afterM => .inl 14
    | .dInp => .inl 15
    | .dX => .inl 16
    | .dS => .inl 17
    | .dSR => .inl 18
    | .dR => .inl 19
    | .dRB => .inl 20
    | .dN => .inl 21
    | .dK => .inl 22
    | .dJ => .inl 23
    | .dAcc false => .inl 24
    | .dAcc true => .inl 25
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j))
    | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j))
    | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .ps
    | .inl ⟨2, _⟩ => .pr
    | .inl ⟨3, _⟩ => .revS
    | .inl ⟨4, _⟩ => .revR
    | .inl ⟨5, _⟩ => .drainN
    | .inl ⟨6, _⟩ => .prepK
    | .inl ⟨7, _⟩ => .jLoop
    | .inl ⟨8, _⟩ => .copyX1
    | .inl ⟨9, _⟩ => .copyX2
    | .inl ⟨10, _⟩ => .zip
    | .inl ⟨11, _⟩ => .restK
    | .inl ⟨12, _⟩ => .restR
    | .inl ⟨13, _⟩ => .mvM
    | .inl ⟨14, _⟩ => .afterM
    | .inl ⟨15, _⟩ => .dInp
    | .inl ⟨16, _⟩ => .dX
    | .inl ⟨17, _⟩ => .dS
    | .inl ⟨18, _⟩ => .dSR
    | .inl ⟨19, _⟩ => .dR
    | .inl ⟨20, _⟩ => .dRB
    | .inl ⟨21, _⟩ => .dN
    | .inl ⟨22, _⟩ => .dK
    | .inl ⟨23, _⟩ => .dJ
    | .inl ⟨24, _⟩ => .dAcc false
    | .inl ⟨25, _⟩ => .dAcc true
    | .inl ⟨_ + 26, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j
    | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j
    | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
    | .inr (.inr (⟨_ + 4, h⟩, _)) => absurd h (by omega)
  left_inv := by
    rintro (_ | _ | _ | _ | _ | j | j | j | j | j | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _)) <;> rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (p : Polynomial ℕ) : Fintype (Ph p) :=
  Fintype.ofEquiv _ (phEquiv p).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn k (fun _ => Bool) M.Γ

private def lS (M : FinTM2) (p : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS M p q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q)
  | .load f q => .load (fun v => (f v.1, v.2)) (lS M p q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS M p q₁) (lS M p q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .afterM

private def pushMany (M : FinTM2) (p : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | 0, q => q
  | m + 1, q => .push (.inl k) (fun _ => true) (pushMany M p k m q)

private def prg (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph p → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool)
  | .inl l => lS M p (M.m l)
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
               .push (.inl .xCopy) (fun v => v.2.1.getD false) <|
               .push (.inl .xCopy) (fun _ => true) <|
               .push (.inl .xCopy) (fun _ => false) <|
               .push (.inl .nStk) (fun _ => true) <|
               .load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .px)
              (.load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .dInp))
           (.push (.inl .xCopy) (fun _ => false) <|
            .load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .ps))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .dInp)
  | .inr .ps =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .sRev) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .ps)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pr)
  | .inr .pr =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .rRev) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pr)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revS)
  | .inr .revS =>
    .pop (.inl .sRev) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .sRem) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revS)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revR)
  | .inr .revR =>
    .pop (.inl .rRev) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .rBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revR)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAdd j) =>
    pushMany M p .kStk (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        .goto fun _ => .inr (.hMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainN
  | .inr (.hMulMove j) =>
    .pop (.inl .kStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulMove j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuter j))
  | .inr (.hMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopy j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .kStk) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulRest j))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.hMulOuter j))
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .drainN)
        (.push (.inl .jRem) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .prepK)
  | .inr .prepK =>
    .pop (.inl .kStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .kSave) (fun _ => true) <|
         .push (.inl .jRem) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .prepK)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .jLoop)
  | .inr .jLoop =>
    .pop (.inl .jRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .copyX1)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr (.dAcc true))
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
    .pop (.inl .kSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .kTmp) (fun _ => true) <|
         .pop (.inl .rBuf) (fun v o => (v.1, o, none)) <|
         .pop (.inl .sRem) (fun v o => (v.1, v.2.1, o)) <|
         .branch (fun v => v.2.1.isSome)
           (.push (.inl .rTmp) (fun v => v.2.1.getD false) <|
            .branch (fun v => v.2.2.isSome)
              (.push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun v => xor (v.2.1.getD false) (v.2.2.getD false)) <|
               .push (.inl .acc) (fun _ => false) <|
               .load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .zip)
              (.load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .zip))
           (.load (fun v => (v.1, none, none)) <|
            .goto fun _ => .inr .zip))
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restK)
  | .inr .restK =>
    .pop (.inl .kTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .kSave) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restK)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restR)
  | .inr .restR =>
    .pop (.inl .rTmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .rBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .restR)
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
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .dInp)
        (.load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .jLoop)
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
    .pop (.inl .sRev) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dS)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dSR)
  | .inr .dSR =>
    .pop (.inl .sRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dSR)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dR)
  | .inr .dR =>
    .pop (.inl .rRev) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dR)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dRB)
  | .inr .dRB =>
    .pop (.inl .rBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dRB)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dN)
  | .inr .dN =>
    .pop (.inl .nStk) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dN)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dK)
  | .inr .dK =>
    .pop (.inl .kSave) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dK)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dJ)
  | .inr .dJ =>
    .pop (.inl .jRem) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dJ)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dAcc false))
  | .inr (.dAcc res) =>
    .pop (.inl .xCopy) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dAcc res))
        (.pop (.inl .sRem) (fun v o => (v.1, o, none)) <|
         .branch (fun v => v.2.1.isSome)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dAcc res))
           (.pop (.inl .rBuf) (fun v o => (v.1, o, none)) <|
            .branch (fun v => v.2.1.isSome)
              (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dAcc res))
              (.pop (.inl .kSave) (fun v o => (v.1, o, none)) <|
               .branch (fun v => v.2.1.isSome)
                 (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr (.dAcc res))
                 (.push (.inr M.k₁) (fun _ => eOut.symm res) <|
                  .load (fun v => (v.1, none, none)) <| .halt))))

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
    main := .inr .px
    σ := M.σ × Option Bool × Option Bool
    initialState := (M.initialState, none, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p eIn eOut }

private def mk (M : FinTM2)
    (i xc xt sr srem rr rb rt n k ks kt jr t nt a : List Bool)
    (S : ∀ s, List (M.Γ s)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .xCopy => xc
  | .inl .xTmp => xt
  | .inl .sRev => sr
  | .inl .sRem => srem
  | .inl .rRev => rr
  | .inl .rBuf => rb
  | .inl .rTmp => rt
  | .inl .nStk => n
  | .inl .kStk => k
  | .inl .kSave => ks
  | .inl .kTmp => kt
  | .inl .jRem => jr
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inl .acc => a
  | .inr s => S s

@[simp] private lemma ur (M : FinTM2)
    (i xc xt sr srem rr rb rt n k ks kt jr t nt a : List Bool)
    (S : ∀ s, List (M.Γ s)) (s : M.K) (v : List (M.Γ s)) :
    update (mk M i xc xt sr srem rr rb rt n k ks kt jr t nt a S) (.inr s) v =
      mk M i xc xt sr srem rr rb rt n k ks kt jr t nt a (update S s v) := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : j = s
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lC (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr : List Bool) (c : M.Cfg) : (N M p eIn eOut).Cfg :=
  { l := match c.l with | some l => some (.inl l) | none => some (.inr .afterM)
    var := (c.var, none, none)
    stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] [] c.stk }

private lemma stepAux_lS (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ s, List (M.Γ s)) :
    TM2.stepAux (lS M p q) (v, none, none)
        (mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] [] S) =
      lC M p eIn eOut xc srem rb ks jr (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s f q ih =>
    simp only [lS, TM2.stepAux, mk]; rw [ur]; exact ih v (update S s (f v :: S s))
  | peek s f q ih =>
    simp only [lS, TM2.stepAux, mk]; exact ih (f v (S s).head?) S
  | pop s f q ih =>
    simp only [lS, TM2.stepAux, mk]; rw [ur]; exact ih (f v (S s).head?) (update S s (S s).tail)
  | load f q ih => simp only [lS, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lS, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [lS, TM2.stepAux, lC]; rfl
  | halt => simp [lS, TM2.stepAux, lC]; rfl

private lemma iter_lC_active (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr : List Bool) :
    ∀ (steps : ℕ) (c : M.Cfg) (out : List (M.Γ M.k₁)),
      (flip bind M.step)^[steps] (some c) = some (haltList M out) →
      ∃ m ≤ steps, (flip bind (N M p eIn eOut).step)^[m]
          (some (lC M p eIn eOut xc srem rb ks jr c)) =
        some (lC M p eIn eOut xc srem rb ks jr (haltList M out)) := by
  intro steps
  induction steps with
  | zero =>
    intro c out h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    exact ⟨0, le_rfl, by simp [h]⟩
  | succ steps ih =>
    intro c out h
    rcases c with ⟨_ | l, var, stk⟩
    · rw [Function.iterate_succ_apply] at h
      have hnone : flip bind M.step (some ⟨none, var, stk⟩) = none := rfl
      rw [hnone] at h
      have hstuck : ∀ t, (flip bind M.step)^[t] none = none := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply]; exact iht
      rw [hstuck] at h
      cases h
    · rw [Function.iterate_succ_apply] at h
      have hst : flip bind M.step (some ⟨some l, var, stk⟩) =
          some (TM2.stepAux (M.m l) var stk) := rfl
      rw [hst] at h
      obtain ⟨m, hm, hrun⟩ := ih (TM2.stepAux (M.m l) var stk) out h
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstN : flip bind (N M p eIn eOut).step
          (some (lC M p eIn eOut xc srem rb ks jr ⟨some l, var, stk⟩)) =
          some (lC M p eIn eOut xc srem rb ks jr (TM2.stepAux (M.m l) var stk)) := by
        simp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M p eIn eOut xc srem rb ks jr (M.m l) var stk)
      rw [hstN]; exact hrun

private lemma stepAux_pushMany_kStk (M : FinTM2) (p : Polynomial ℕ)
    (m : ℕ) (q : TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool × Option Bool))
    (v : M.σ × Option Bool × Option Bool) (xc srem rb n k : List Bool) :
    TM2.stepAux (pushMany M p .kStk m q) v
        (mk M [] xc [] [] srem [] rb [] n k [] [] [] [] [] [] (fun _ => [])) =
      TM2.stepAux q v
        (mk M [] xc [] [] srem [] rb [] n (List.replicate m true ++ k) [] [] [] [] [] []
          (fun _ => [])) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hupd : update (mk M [] xc [] [] srem [] rb [] n k [] [] [] [] [] [] (fun _ => []))
        (.inl .kStk) (true :: k) =
        mk M [] xc [] [] srem [] rb [] n (true :: k) [] [] [] [] [] [] (fun _ => []) := by
      funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [hupd, ih (true :: k)]
    congr 1
    funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px_some (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x s rest xc nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none, none),
              stk := mk M (delimit (bitEncode (delimit x ++ s)) ++ rest)
                xc [] [] [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .ps), var := (M.initialState, none, none),
             stk := mk M (delimit (bitEncode s) ++ rest)
               ((delimit (bitEncode x)).reverse ++ xc) [] [] [] [] [] []
               (List.replicate x.length true ++ nS) [] [] [] [] [] [] [] (fun _ => []) } := by
  induction x generalizing xc nS with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hbe1 : bitEncode (false :: s) = true :: false :: false :: bitEncode s := rfl
    simp only [delimit, List.singleton_append, hbe1, hbe0, List.length_nil, Nat.zero_add,
      List.replicate_zero, List.nil_append, List.reverse_cons, List.reverse_nil]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, Option.getD,
      beq_iff_eq, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (true :: b :: (delimit xs ++ s)) =
        true :: true :: false :: true :: b :: false :: bitEncode (delimit xs ++ s) := rfl
    have hbeX : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (delimit (b :: xs) ++ s)) ++ rest)
                  xc [] [] [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode (delimit xs ++ s)) ++ rest)
                 (false :: true :: b :: true :: true :: true :: xc) [] [] [] [] [] []
                 (true :: nS) [] [] [] [] [] [] [] (fun _ => []) } := by
      simp only [delimit, List.cons_append, hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbeX, delimit, List.replicate_succ', List.append_assoc]

private lemma run_px_none (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (z rest xc nS : List Bool) (hnone : undelimit z = none) :
    ∃ (steps : ℕ) (xc' nS' : List Bool),
      steps ≤ z.length + 1 ∧ xc'.length ≤ 6 * z.length + xc.length ∧
      nS'.length ≤ z.length + nS.length ∧
      (flip bind (N M p eIn eOut).step)^[steps]
        (some { l := some (.inr .px), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode z) ++ rest)
                  xc [] [] [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .dInp), var := (M.initialState, none, none),
               stk := mk M rest xc' [] [] [] [] [] [] nS' [] [] [] [] [] [] [] (fun _ => []) } := by
  generalize hlen : z.length = n
  induction n using Nat.strong_induction_on generalizing z xc nS with
  | h n ih =>
    cases z with
    | nil =>
      refine ⟨1, xc, nS, by simp, by simp, by simp, ?_⟩
      have hbe0 : bitEncode ([] : List Bool) = [] := rfl
      rw [hbe0]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c zs =>
      cases c with
      | false => simp [undelimit] at hnone
      | true =>
        cases zs with
        | nil =>
          refine ⟨1, xc, nS, by simp, by simp, by simp, ?_⟩
          have hbe1 : bitEncode [true] = [true, true, false] := rfl
          rw [hbe1]
          dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
            prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, Option.getD,
            beq_iff_eq, cond]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
          rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
            simp [mk, update]
        | cons b zs' =>
          have hnone' : undelimit zs' = none := by
            simp only [undelimit, Option.map_eq_none_iff] at hnone
            exact hnone
          have hbe : bitEncode (true :: b :: zs') =
              true :: true :: false :: true :: b :: false :: bitEncode zs' := rfl
          have h1 : flip bind (N M p eIn eOut).step
              (some { l := some (.inr .px), var := (M.initialState, none, none),
                      stk := mk M (delimit (bitEncode (true :: b :: zs')) ++ rest)
                        xc [] [] [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
              some { l := some (.inr .px), var := (M.initialState, none, none),
                     stk := mk M (delimit (bitEncode zs') ++ rest)
                       (false :: true :: b :: true :: true :: true :: xc) [] [] [] [] [] []
                       (true :: nS) [] [] [] [] [] [] [] (fun _ => []) } := by
            rw [hbe]
            dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
              delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
            apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
            rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
              simp [mk, update]
          obtain ⟨st, xc', nS', hst, hxc, hnS, hrun⟩ :=
            ih zs'.length (by simp at hlen; omega) zs'
              (false :: true :: b :: true :: true :: true :: xc) (true :: nS) hnone' rfl
          refine ⟨st + 1, xc', nS', by simp at hlen ⊢; omega, by simp at hlen hxc ⊢; omega,
            by simp at hlen hnS ⊢; omega, ?_⟩
          rw [Function.iterate_succ_apply, h1]; exact hrun

private lemma run_ps (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (s rest xc sr nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[s.length + 1]
      (some { l := some (.inr .ps), var := (M.initialState, none, none),
              stk := mk M (delimit (bitEncode s) ++ rest)
                xc [] sr [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .pr), var := (M.initialState, none, none),
             stk := mk M rest xc [] (s.reverse ++ sr) [] [] [] [] nS [] [] [] [] [] [] []
               (fun _ => []) } := by
  induction s generalizing sr with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, beq_iff_eq, cond,
      List.reverse_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b ss ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: ss) = true :: b :: false :: bitEncode ss := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .ps), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (b :: ss)) ++ rest)
                  xc [] sr [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .ps), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode ss) ++ rest)
                 xc [] (b :: sr) [] [] [] [] nS [] [] [] [] [] [] [] (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_pr (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (r xc sr rr nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[r.length + 1]
      (some { l := some (.inr .pr), var := (M.initialState, none, none),
              stk := mk M (bitEncode r) xc [] sr [] rr [] [] nS [] [] [] [] [] [] []
                (fun _ => []) }) =
      some { l := some (.inr .revS), var := (M.initialState, none, none),
             stk := mk M [] xc [] sr [] (r.reverse ++ rr) [] [] nS [] [] [] [] [] [] []
               (fun _ => []) } := by
  induction r generalizing rr with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons b rs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: rs) = true :: b :: false :: bitEncode rs := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .pr), var := (M.initialState, none, none),
                stk := mk M (bitEncode (b :: rs)) xc [] sr [] rr [] [] nS [] [] [] [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .pr), var := (M.initialState, none, none),
               stk := mk M (bitEncode rs) xc [] sr [] (b :: rr) [] [] nS [] [] [] [] [] [] []
                 (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_revS (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc sr srem rr nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[sr.length + 1]
      (some { l := some (.inr .revS), var := (M.initialState, none, none),
              stk := mk M [] xc [] sr srem rr [] [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .revR), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] (sr.reverse ++ srem) rr [] [] nS [] [] [] [] [] [] []
               (fun _ => []) } := by
  induction sr generalizing srem with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .revS), var := (M.initialState, none, none),
                stk := mk M [] xc [] (c :: cs) srem rr [] [] nS [] [] [] [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .revS), var := (M.initialState, none, none),
               stk := mk M [] xc [] cs (c :: srem) rr [] [] nS [] [] [] [] [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_revR (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rr rb nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[rr.length + 1]
      (some { l := some (.inr .revR), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem rr rb [] nS [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] (rr.reverse ++ rb) [] nS [] [] [] [] [] [] []
               (fun _ => []) } := by
  induction rr generalizing rb with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .revR), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem (c :: cs) rb [] nS [] [] [] [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .revR), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem cs (c :: rb) [] nS [] [] [] [] [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private def horner (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => horner p n k * n + p.coeff (p.natDegree - k)

private lemma horner_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      horner p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i := by
  intro k hk
  induction k with
  | zero => simp [horner]
  | succ k ih =>
    rw [horner, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_zero]
    have hsub : p.natDegree + 1 - (k + 1) = p.natDegree - k := by omega
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : p.natDegree + 1 - k + i = p.natDegree - k + (i + 1) := by omega
    rw [hidx, pow_succ, mul_assoc]

private lemma horner_eval (p : Polynomial ℕ) (n : ℕ) :
    horner p n (p.natDegree + 1) = p.eval n := by
  rw [horner_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  simp

private lemma horner_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    horner p n k ≤ p.eval (n + 1) := by
  rw [horner_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  set off := p.natDegree + 1 - k
  have hle1 : ∑ i ∈ Finset.range k, p.coeff (off + i) * n ^ i ≤
      ∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i) := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
      _ ≤ (n + 1) ^ (off + i) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i off)
  refine le_trans hle1 ?_
  have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k, off + a = off + b → a = b := by
    intro a _ b _ h; omega
  have hsub : (Finset.range k).image (fun i => off + i) ⊆ Finset.range (p.natDegree + 1) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    omega
  have himg : ∑ i ∈ (Finset.range k).image (fun i => off + i), p.coeff i * (n + 1) ^ i =
      ∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i) :=
    Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_sum_of_subset hsub

private lemma run_hMulRest (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (xc srem rb k t : List Bool) (c r : ℕ) :
    (flip bind (N M p eIn eOut).step)^[c + 1]
      (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] (List.replicate r true) k [] [] [] t
                (List.replicate c true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] (List.replicate (c + r) true) k [] [] [] t
               [] [] (fun _ => []) } := by
  induction c generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (List.replicate r true) k [] [] [] t
                  (List.replicate (c + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] (List.replicate (r + 1) true) k [] [] [] t
                 (List.replicate c true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopy (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (xc srem rb t : List Bool) (c k nt : ℕ) :
    (flip bind (N M p eIn eOut).step)^[c + 1]
      (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] (List.replicate c true) (List.replicate k true)
                [] [] [] t (List.replicate nt true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulRest j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] [] (List.replicate (c + k) true)
               [] [] [] t (List.replicate (c + nt) true) [] (fun _ => []) } := by
  induction c generalizing k nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (List.replicate (c + 1) true)
                  (List.replicate k true) [] [] [] t (List.replicate nt true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] (List.replicate c true)
                 (List.replicate (k + 1) true) [] [] [] t (List.replicate (nt + 1) true) []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (k + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuter (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (xc srem rb : List Bool) (n m k : ℕ) :
    (flip bind (N M p eIn eOut).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true) (List.replicate k true)
                [] [] [] (List.replicate m true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
               (List.replicate (m * n + k) true) [] [] [] [] [] [] (fun _ => []) } := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                  (List.replicate k true) [] [] [] (List.replicate (m + 1) true) [] []
                  (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                 (List.replicate k true) [] [] [] (List.replicate m true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have h2 := run_hMulCopy M p eIn eOut j xc srem rb (List.replicate m true) n k 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRest M p eIn eOut j xc srem rb (List.replicate (n + k) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + k)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulMove (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (xc srem rb n : List Bool) (c t : ℕ) :
    (flip bind (N M p eIn eOut).step)^[c + 1]
      (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] n (List.replicate c true) [] [] []
                (List.replicate t true) [] [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] n [] [] [] [] (List.replicate (c + t) true)
               [] [] (fun _ => []) } := by
  induction c generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] n (List.replicate (c + 1) true) [] [] []
                  (List.replicate t true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove j)), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] n (List.replicate c true) [] [] []
                 (List.replicate (t + 1) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_horner_from (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb : List Bool) (n rem : ℕ) (hrem : rem ≤ p.natDegree) :
    ∃ steps ≤ rem * (p.eval (n + 1) * (2 * n + 4) + 3) + 1,
      (flip bind (N M p eIn eOut).step)^[steps]
        (some { l := some (.inr (.hAdd ⟨p.natDegree - rem, by omega⟩)),
                var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                  (List.replicate (horner p n (p.natDegree - rem) * n) true)
                  [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                 (List.replicate (p.eval n) true) [] [] [] [] [] [] (fun _ => []) } := by
  induction rem with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    have hcoeff : p.coeff 0 + horner p n p.natDegree * n = p.eval n := by
      rw [← horner_eval p n, horner, Nat.sub_self, Nat.add_comm]
    simp only [Nat.sub_zero]
    rw [Function.iterate_one]; dsimp only [flip, Bind.bind, Option.bind]
    simp only [FinTM2.step, TM2.step, N, prg]
    erw [stepAux_pushMany_kStk]
    simp only [lt_irrefl, ↓reduceDIte, TM2.stepAux]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hcoeff]
  | succ r ih =>
    set idx := p.natDegree - (r + 1) with hidx
    have hlt : idx < p.natDegree := by omega
    have hnext : idx + 1 = p.natDegree - r := by omega
    have hadd_val : p.coeff (p.natDegree - idx) + horner p n idx * n = horner p n (idx + 1) := by
      rw [horner, Nat.add_comm]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hAdd ⟨idx, by omega⟩)), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                  (List.replicate (horner p n idx * n) true) [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove ⟨idx, hlt⟩)), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] (List.replicate n true)
                 (List.replicate (horner p n (idx + 1)) true) [] [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind]
      simp only [FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_kStk]
      simp only [hlt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, hadd_val]
    have h2 := run_hMulMove M p eIn eOut ⟨idx, hlt⟩ xc srem rb (List.replicate n true)
      (horner p n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter M p eIn eOut ⟨idx, hlt⟩ xc srem rb n (horner p n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨st, hst, hrest⟩ := ih (by omega)
    have hfin : (⟨idx + 1, Nat.succ_lt_succ hlt⟩ : Fin (p.natDegree + 1)) =
        ⟨p.natDegree - r, by omega⟩ := Fin.ext hnext
    rw [hfin, hnext] at h3
    refine ⟨st + ((horner p n (idx + 1) * (2 * n + 3) + 1) +
        (horner p n (idx + 1) + 1) + 1), ?_, ?_⟩
    · have hb : horner p n (idx + 1) ≤ p.eval (n + 1) :=
        horner_le_eval_succ p n (idx + 1) (by omega)
      have hmul : horner p n (idx + 1) * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
        Nat.mul_le_mul_right _ hb
      have hstep : (horner p n (idx + 1) * (2 * n + 3) + 1) +
          (horner p n (idx + 1) + 1) + 1 = horner p n (idx + 1) * (2 * n + 4) + 3 := by ring
      have hmul2 : (r + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
          r * (p.eval (n + 1) * (2 * n + 4) + 3) + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one, h1, h2]
      rw [hnext, h3]
      exact hrest

private lemma run_drainN (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb n k : List Bool) :
    (flip bind (N M p eIn eOut).step)^[n.length + 1]
      (some { l := some (.inr .drainN), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] n k [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .prepK), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] [] k [] [] [true] [] [] [] (fun _ => []) } := by
  induction n with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .drainN), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] (c :: cs) k [] [] [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] cs k [] [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_prepK (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb : List Bool) (k ks jr : ℕ) :
    (flip bind (N M p eIn eOut).step)^[k + 1]
      (some { l := some (.inr .prepK), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] [] (List.replicate k true)
                (List.replicate ks true) [] (List.replicate jr true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr .jLoop), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] [] [] (List.replicate (k + ks) true) []
               (List.replicate (k + jr) true) [] [] [] (fun _ => []) } := by
  induction k generalizing ks jr with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .prepK), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] [] (List.replicate (k + 1) true)
                  (List.replicate ks true) [] (List.replicate jr true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .prepK), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] [] (List.replicate k true)
                 (List.replicate (ks + 1) true) [] (List.replicate (jr + 1) true) [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (ks + 1) (jr + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_copyX1 (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc xt srem rb ks jr : List Bool) :
    (flip bind (N M p eIn eOut).step)^[xc.length + 1]
      (some { l := some (.inr .copyX1), var := (M.initialState, none, none),
              stk := mk M [] xc xt [] srem [] rb [] [] [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .copyX2), var := (M.initialState, none, none),
             stk := mk M [] [] (xc.reverse ++ xt) [] srem [] rb [] [] [] ks [] jr [] [] []
               (fun _ => []) } := by
  induction xc generalizing xt with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .copyX1), var := (M.initialState, none, none),
                stk := mk M [] (c :: cs) xt [] srem [] rb [] [] [] ks [] jr [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .copyX1), var := (M.initialState, none, none),
               stk := mk M [] cs (c :: xt) [] srem [] rb [] [] [] ks [] jr [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_copyX2 (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc xt srem rb ks jr a : List Bool) :
    (flip bind (N M p eIn eOut).step)^[xt.length + 1]
      (some { l := some (.inr .copyX2), var := (M.initialState, none, none),
              stk := mk M [] xc xt [] srem [] rb [] [] [] ks [] jr [] [] a (fun _ => []) }) =
      some { l := some (.inr .zip), var := (M.initialState, none, none),
             stk := mk M [] (xt.reverse ++ xc) [] [] srem [] rb [] [] [] ks [] jr [] []
               (xt.reverse ++ a) (fun _ => []) } := by
  induction xt generalizing xc a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .copyX2), var := (M.initialState, none, none),
                stk := mk M [] xc (c :: cs) [] srem [] rb [] [] [] ks [] jr [] [] a
                  (fun _ => []) }) =
        some { l := some (.inr .copyX2), var := (M.initialState, none, none),
               stk := mk M [] (c :: xc) cs [] srem [] rb [] [] [] ks [] jr [] [] (c :: a)
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_zip (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc jr : List Bool) (k : ℕ) (srem rb rt a : List Bool) (kt : ℕ) :
    (flip bind (N M p eIn eOut).step)^[k + 1]
      (some { l := some (.inr .zip), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb rt [] [] (List.replicate k true)
                (List.replicate kt true) jr [] [] a (fun _ => []) }) =
      some { l := some (.inr .restK), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] (srem.drop k) [] (rb.drop k) ((rb.take k).reverse ++ rt)
               [] [] [] (List.replicate (k + kt) true) jr [] []
               ((bitEncode (List.zipWith Bool.xor (rb.take k) (srem.take k))).reverse ++ a)
               (fun _ => []) } := by
  induction k generalizing srem rb rt a kt with
  | zero =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    simp only [Nat.zero_add, List.replicate_zero, List.drop_zero, List.take_zero, List.zipWith_nil_left,
      hbe0, List.reverse_nil, List.nil_append]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    cases rb with
    | nil =>
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .zip), var := (M.initialState, none, none),
                  stk := mk M [] xc [] [] srem [] [] rt [] [] (List.replicate (k + 1) true)
                    (List.replicate kt true) jr [] [] a (fun _ => []) }) =
          some { l := some (.inr .zip), var := (M.initialState, none, none),
                 stk := mk M [] xc [] [] srem.tail [] [] rt [] [] (List.replicate k true)
                   (List.replicate (kt + 1) true) jr [] [] a (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      have hdrop : srem.tail.drop k = srem.drop (k + 1) := by cases srem <;> simp
      rw [h1, ih srem.tail [] rt a (kt + 1)]
      congr 1; congr 1; funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, hdrop, Nat.add_comm, Nat.add_left_comm]
    | cons r0 rs =>
      cases srem with
      | nil =>
        have h1 : flip bind (N M p eIn eOut).step
            (some { l := some (.inr .zip), var := (M.initialState, none, none),
                    stk := mk M [] xc [] [] [] [] (r0 :: rs) rt [] [] (List.replicate (k + 1) true)
                      (List.replicate kt true) jr [] [] a (fun _ => []) }) =
            some { l := some (.inr .zip), var := (M.initialState, none, none),
                   stk := mk M [] xc [] [] [] [] rs (r0 :: rt) [] [] (List.replicate k true)
                     (List.replicate (kt + 1) true) jr [] [] a (fun _ => []) } := by
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD, cond]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
            simp [mk, update]
        rw [h1, ih [] rs (r0 :: rt) a (kt + 1)]
        congr 1; congr 1; funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
      | cons s0 ss =>
        have h1 : flip bind (N M p eIn eOut).step
            (some { l := some (.inr .zip), var := (M.initialState, none, none),
                    stk := mk M [] xc [] [] (s0 :: ss) [] (r0 :: rs) rt [] []
                      (List.replicate (k + 1) true) (List.replicate kt true) jr [] [] a
                      (fun _ => []) }) =
            some { l := some (.inr .zip), var := (M.initialState, none, none),
                   stk := mk M [] xc [] [] ss [] rs (r0 :: rt) [] [] (List.replicate k true)
                     (List.replicate (kt + 1) true) jr [] []
                     (false :: xor r0 s0 :: true :: a) (fun _ => []) } := by
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.replicate_succ, List.head?, List.tail, Option.isSome, Option.getD, cond]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
            simp [mk, update]
        have hbe : bitEncode (xor r0 s0 :: List.zipWith Bool.xor (rs.take k) (ss.take k)) =
            true :: xor r0 s0 :: false :: bitEncode (List.zipWith Bool.xor (rs.take k) (ss.take k)) :=
          rfl
        rw [h1, ih ss rs (r0 :: rt) (false :: xor r0 s0 :: true :: a) (kt + 1)]
        congr 1; congr 1; funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, hbe, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_restK (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb rt jr a : List Bool) (kt ks : ℕ) :
    (flip bind (N M p eIn eOut).step)^[kt + 1]
      (some { l := some (.inr .restK), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb rt [] [] (List.replicate ks true)
                (List.replicate kt true) jr [] [] a (fun _ => []) }) =
      some { l := some (.inr .restR), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb rt [] [] (List.replicate (kt + ks) true) []
               jr [] [] a (fun _ => []) } := by
  induction kt generalizing ks with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | succ kt ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .restK), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb rt [] [] (List.replicate ks true)
                  (List.replicate (kt + 1) true) jr [] [] a (fun _ => []) }) =
        some { l := some (.inr .restK), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb rt [] [] (List.replicate (ks + 1) true)
                 (List.replicate kt true) jr [] [] a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih (ks + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restR (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb rt ks jr a : List Bool) :
    (flip bind (N M p eIn eOut).step)^[rt.length + 1]
      (some { l := some (.inr .restR), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb rt [] [] ks [] jr [] [] a (fun _ => []) }) =
      some { l := some (.inr .mvM), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] (rt.reverse ++ rb) [] [] [] ks [] jr [] [] a
               (fun _ => []) } := by
  induction rt generalizing rb with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .restR), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb (c :: cs) [] [] ks [] jr [] [] a
                  (fun _ => []) }) =
        some { l := some (.inr .restR), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] (c :: rb) cs [] [] ks [] jr [] [] a
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.append_assoc]

private lemma run_mvM (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr a : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M p eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .mvM), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] a
                (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] []
               (update (fun _ => []) M.k₀ (a.reverse.map eIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .mvM), var := (M.initialState, none, none),
                stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] (c :: cs)
                  (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none, none),
               stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] cs
                 (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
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
    rw [h1, ih]; simp

private lemma step_afterM (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr : List Bool) (res : Bool) :
    flip bind (N M p eIn eOut).step
      (some (lC M p eIn eOut xc srem rb ks jr (haltList M [eOut.invFun res]))) =
      some { l := some (.inr (if res then .dInp else .jLoop)),
             var := (M.initialState, none, none),
             stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] [] (fun _ => []) } := by
  have heq : eOut (eOut.invFun res) = res := eOut.apply_symm_apply res
  have hl : (haltList M [eOut.invFun res]).l = none := rfl
  have hstk : (haltList M [eOut.invFun res]).stk M.k₁ = [eOut.invFun res] := by simp [haltList]
  have hzero : ∀ s : M.K, s ≠ M.k₁ → (haltList M [eOut.invFun res]).stk s = [] := by
    intro s hs; simp [haltList, hs]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC]
  rw [hl]
  dsimp only [N, prg, TM2.stepAux, mk]
  rw [hstk]
  cases res
  · simp only [List.head?_cons, List.tail_cons, Option.map_some, heq,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Option.some.injEq, cond_false]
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

private lemma run_dAcc_k (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (res : Bool) (ks : List Bool) :
    (flip bind (N M p eIn eOut).step)^[ks.length + 1]
      (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
      some (haltList (N M p eIn eOut) [eOut.symm res]) := by
  induction ks with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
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
      · subst hs; simp [mk, update]; try rfl
      · simp [mk, update, hs]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] [] [] [] [] [] [] (c :: cs) [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] [] [] [] [] [] [] cs [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_dAcc_rb (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (res : Bool) (rb ks : List Bool) :
    (flip bind (N M p eIn eOut).step)^[rb.length]
      (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
  induction rb with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] [] [] (c :: cs) [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] [] [] cs [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_dAcc_sr (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (res : Bool) (srem rb ks : List Bool) :
    (flip bind (N M p eIn eOut).step)^[srem.length]
      (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
  induction srem with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
                stk := mk M [] [] [] [] (c :: cs) [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
               stk := mk M [] [] [] [] cs [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_dAcc_xc (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (res : Bool) (xc srem rb ks : List Bool) :
    (flip bind (N M p eIn eOut).step)^[xc.length]
      (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
  induction xc with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
                stk := mk M [] (c :: cs) [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
               stk := mk M [] cs [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    rw [h1]; exact ih

private lemma run_dAcc (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (res : Bool) (xc srem rb ks : List Bool) :
    (flip bind (N M p eIn eOut).step)^[
        (ks.length + 1) + rb.length + srem.length + xc.length]
      (some { l := some (.inr (.dAcc res)), var := (M.initialState, none, none),
              stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] [] [] [] [] (fun _ => []) }) =
      some (haltList (N M p eIn eOut) [eOut.symm res]) := by
  rw [Function.iterate_add_apply, run_dAcc_xc, Function.iterate_add_apply, run_dAcc_sr,
    Function.iterate_add_apply, run_dAcc_rb]
  exact run_dAcc_k M p eIn eOut res ks

private lemma run_dLoop (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i xc sr srem rr rb n ks jr : List Bool) :
    ∃ steps ≤ i.length + xc.length + sr.length + srem.length + rr.length + rb.length +
        n.length + ks.length + jr.length + 10,
      (flip bind (N M p eIn eOut).step)^[steps]
        (some { l := some (.inr .dInp), var := (M.initialState, none, none),
                stk := mk M i xc [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
        some (haltList (N M p eIn eOut) [eOut.symm false]) := by
  have h1 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dInp), var := (M.initialState, none, none),
              stk := mk M l xc [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dX), var := (M.initialState, none, none),
             stk := mk M [] xc [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dInp), var := (M.initialState, none, none),
                  stk := mk M (c :: cs) xc [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none, none),
                 stk := mk M cs xc [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dX), var := (M.initialState, none, none),
              stk := mk M [] l [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dS), var := (M.initialState, none, none),
             stk := mk M [] [] [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dX), var := (M.initialState, none, none),
                  stk := mk M [] (c :: cs) [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dX), var := (M.initialState, none, none),
                 stk := mk M [] cs [] sr srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dS), var := (M.initialState, none, none),
              stk := mk M [] [] [] l srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dSR), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dS), var := (M.initialState, none, none),
                  stk := mk M [] [] [] (c :: cs) srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dS), var := (M.initialState, none, none),
                 stk := mk M [] [] [] cs srem rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dSR), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] l rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dR), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dSR), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] (c :: cs) rr rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dSR), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] cs rr rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h5 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dR), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] l rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dRB), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dR), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] (c :: cs) rb [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dR), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] cs rb [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h6 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dRB), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] l [] n [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dN), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] n [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dRB), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] (c :: cs) [] n [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dRB), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] cs [] n [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h7 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dN), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] l [] ks [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dK), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] ks [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dN), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] (c :: cs) [] ks [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dN), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] cs [] ks [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h8 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dK), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] l [] jr [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dJ), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] jr [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dK), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] (c :: cs) [] jr [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dK), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] cs [] jr [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h9 : ∀ l : List Bool, (flip bind (N M p eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dJ), var := (M.initialState, none, none),
              stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] l [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.dAcc false)), var := (M.initialState, none, none),
             stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .dJ), var := (M.initialState, none, none),
                  stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] (c :: cs) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dJ), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] [] [] [] [] [] cs [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update]
      rw [hs]; exact ih
  have h10 := run_dAcc_k M p eIn eOut false []
  simp only [List.length_nil, Nat.zero_add] at h10
  refine ⟨1 + (jr.length + 1) + (ks.length + 1) + (n.length + 1) + (rb.length + 1) +
      (rr.length + 1) + (srem.length + 1) + (sr.length + 1) + (xc.length + 1) + (i.length + 1),
    by omega, ?_⟩
  rw [Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
    Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
    Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
    Function.iterate_add_apply, h7, Function.iterate_add_apply, h8,
    Function.iterate_add_apply, h9]
  exact h10

private lemma lC_initList (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (xc srem rb ks jr l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none, none),
       stk := mk M [] xc [] [] srem [] rb [] [] [] ks [] jr [] [] []
         (update (fun _ => []) M.k₀ (l.map eIn.symm)) } : (N M p eIn eOut).Cfg) =
      lC M p eIn eOut xc srem rb ks jr (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : s = M.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma undelimit_eq_some_iff (z x s : List Bool) :
    undelimit z = some (x, s) → z = delimit x ++ s := by
  generalize hlen : z.length = n
  induction n using Nat.strong_induction_on generalizing z x s with
  | h n ih =>
    intro h
    cases z with
    | nil => simp [undelimit] at h
    | cons c zs =>
      cases c with
      | false =>
        simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | true =>
        cases zs with
        | nil => simp [undelimit] at h
        | cons b zs' =>
          simp only [undelimit, Option.map_eq_some_iff] at h
          obtain ⟨⟨x', s'⟩, hu, hpair⟩ := h
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          rw [ih zs'.length (by simp at hlen; omega) zs' x' s' rfl hu]
          rfl

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp [ih]; omega

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma run_jLoop (R' : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding :
        Computability.Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R')
    (p : Polynomial ℕ) (x s r : List Bool) (k L : ℕ)
    (hL : 6 * x.length + 1 + 3 * r.length ≤ L) :
    ∀ (rem j0 : ℕ),
      ∃ steps ≤ rem * (3 * k + 3 * L + 15 + M.time.eval L) +
          (k + (delimit (bitEncode x)).length + s.length + r.length + rem + 15),
        (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[steps]
          (some { l := some (.inr .jLoop), var := (M.tm.initialState, none, none),
                  stk := mk M.tm [] (delimit (bitEncode x)).reverse [] [] (s.drop (j0 * k)) [] r []
                    [] [] (List.replicate k true) [] (List.replicate rem true) [] [] []
                    (fun _ => []) }) =
          some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
            [M.outputAlphabet.symm
              ((List.range rem).all fun d =>
                !R' (x, List.zipWith Bool.xor (r.take k) ((s.drop ((j0 + d) * k)).take k)))]) := by
  intro rem
  induction rem with
  | zero =>
    intro j0
    have h1 : flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step
        (some { l := some (.inr .jLoop), var := (M.tm.initialState, none, none),
                stk := mk M.tm [] (delimit (bitEncode x)).reverse [] [] (s.drop (j0 * k)) [] r []
                  [] [] (List.replicate k true) [] (List.replicate 0 true) [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr (.dAcc true)), var := (M.tm.initialState, none, none),
               stk := mk M.tm [] (delimit (bitEncode x)).reverse [] [] (s.drop (j0 * k)) [] r []
                 [] [] (List.replicate k true) [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext u
      rcases u with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have h2 := run_dAcc M.tm p M.inputAlphabet M.outputAlphabet true
      (delimit (bitEncode x)).reverse (s.drop (j0 * k)) r (List.replicate k true)
    refine ⟨((List.replicate k true).length + 1) + r.length + (s.drop (j0 * k)).length +
        (delimit (bitEncode x)).reverse.length + 1, ?_, ?_⟩
    · simp only [List.length_replicate, List.length_drop, List.length_reverse]; omega
    · simp only [List.range_zero, List.all_nil]
      rw [Function.iterate_add_apply, Function.iterate_one, h1]
      exact h2
  | succ rem ih =>
    intro j0
    set w := List.zipWith Bool.xor (r.take k) ((s.drop (j0 * k)).take k) with hwdef
    have h1 : flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step
        (some { l := some (.inr .jLoop), var := (M.tm.initialState, none, none),
                stk := mk M.tm [] (delimit (bitEncode x)).reverse [] [] (s.drop (j0 * k)) [] r []
                  [] [] (List.replicate k true) [] (List.replicate (rem + 1) true) [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .copyX1), var := (M.tm.initialState, none, none),
               stk := mk M.tm [] (delimit (bitEncode x)).reverse [] [] (s.drop (j0 * k)) [] r []
                 [] [] (List.replicate k true) [] (List.replicate rem true) [] [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext u
      rcases u with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update]
    have h2 := run_copyX1 M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse [] (s.drop (j0 * k)) r (List.replicate k true)
      (List.replicate rem true)
    simp only [List.reverse_reverse, List.append_nil] at h2
    have h3 := run_copyX2 M.tm p M.inputAlphabet M.outputAlphabet
      [] (delimit (bitEncode x)) (s.drop (j0 * k)) r (List.replicate k true)
      (List.replicate rem true) []
    simp only [List.append_nil] at h3
    have h4 := run_zip M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (List.replicate rem true) k (s.drop (j0 * k)) r []
      (delimit (bitEncode x)).reverse 0
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at h4
    have hdrop : (s.drop (j0 * k)).drop k = s.drop ((j0 + 1) * k) := by
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [hdrop] at h4
    have h5 := run_restK M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (s.drop ((j0 + 1) * k)) (r.drop k) (r.take k).reverse
      (List.replicate rem true) ((bitEncode w).reverse ++ (delimit (bitEncode x)).reverse) k 0
    simp only [List.replicate_zero, Nat.add_zero] at h5
    have h6 := run_restR M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (s.drop ((j0 + 1) * k)) (r.drop k) (r.take k).reverse
      (List.replicate k true) (List.replicate rem true)
      ((bitEncode w).reverse ++ (delimit (bitEncode x)).reverse)
    simp only [List.reverse_reverse, List.take_append_drop] at h6
    set enc := delimit (bitEncode x) ++ bitEncode w with henc
    have hacc : (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse = enc.reverse := by
      rw [henc, List.reverse_append]
    rw [hacc] at h4 h5 h6
    have h7 := run_mvM M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (s.drop ((j0 + 1) * k)) r
      (List.replicate k true) (List.replicate rem true) enc.reverse []
    have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
      funext j; by_cases h : j = M.tm.k₀
      · subst h; simp [update]
      · simp [update, h]
    rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h7
    obtain ⟨⟨stepsM, hstepsM⟩, hstepsM_le⟩ := M.outputsFun (x, w)
    obtain ⟨mM, hmM_le, h8⟩ := iter_lC_active M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (s.drop ((j0 + 1) * k)) r
      (List.replicate k true) (List.replicate rem true) stepsM
      (initList M.tm (List.map M.inputAlphabet.invFun enc))
      (List.map M.outputAlphabet.invFun [R' (x, w)]) hstepsM
    have h9 := step_afterM M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse (s.drop ((j0 + 1) * k)) r
      (List.replicate k true) (List.replicate rem true) (R' (x, w))
    have hwLen : w.length ≤ r.length := by
      simp only [hwdef, List.length_zipWith, List.length_take]; omega
    have hencLen : enc.length ≤ L := by
      have : enc.length = 6 * x.length + 1 + 3 * w.length := by
        simp only [henc, List.length_append, length_delimit, len_bitEncode_list]; omega
      omega
    have hmM_bound : mM ≤ M.time.eval L :=
      le_trans hmM_le (le_trans hstepsM_le (poly_eval_mono M.time hencLen))
    have hxcLen : (delimit (bitEncode x)).length ≤ L := by
      simp only [length_delimit, len_bitEncode_list]; omega
    have hrtLen : (r.take k).length ≤ r.length := by simp
    have hrtLen' : (r.take k).length ≤ L := by omega
    have hrange : (List.range (rem + 1)).all (fun d =>
        !R' (x, List.zipWith Bool.xor (r.take k) ((s.drop ((j0 + d) * k)).take k))) =
        (!R' (x, w) && (List.range rem).all fun d =>
          !R' (x, List.zipWith Bool.xor (r.take k) ((s.drop ((j0 + 1 + d) * k)).take k))) := by
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      simp only [Nat.add_zero, Function.comp_def, ← hwdef]
      congr 1
      refine congrArg (List.all (List.range rem)) (funext fun d => ?_)
      have hidx : (j0 + d.succ) * k = (j0 + 1 + d) * k := by congr 1; omega
      rw [hidx]
    cases hR : R' (x, w) with
    | true =>
      simp only [hR, ↓reduceIte] at h9
      obtain ⟨stD, hstD, h10⟩ := run_dLoop M.tm p M.inputAlphabet M.outputAlphabet
        [] (delimit (bitEncode x)).reverse [] (s.drop ((j0 + 1) * k)) [] r []
        (List.replicate k true) (List.replicate rem true)
      refine ⟨stD + 1 + mM + (enc.reverse.length + 1) + ((r.take k).reverse.length + 1) +
          (k + 1) + (k + 1) + ((delimit (bitEncode x)).length + 1) +
          ((delimit (bitEncode x)).reverse.length + 1) + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_reverse, List.length_drop, List.length_replicate,
          List.length_take] at hstD ⊢
        have hmul : (rem + 1) * (3 * k + 3 * L + 15 + M.time.eval L) =
            rem * (3 * k + 3 * L + 15 + M.time.eval L) + (3 * k + 3 * L + 15 + M.time.eval L) := by
          ring
        omega
      · rw [hrange, hR]; simp only [Bool.not_true, Bool.false_and]
        rw [Function.iterate_add_apply, Function.iterate_one, h1,
          Function.iterate_add_apply, h2, Function.iterate_add_apply, h3,
          Function.iterate_add_apply, h4, Function.iterate_add_apply, h5,
          Function.iterate_add_apply, h6, Function.iterate_add_apply, h7,
          Function.iterate_add_apply, h8, Function.iterate_add_apply, Function.iterate_one]
        have h9' : flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step
            (some (lC M.tm p M.inputAlphabet M.outputAlphabet (delimit (bitEncode x)).reverse
              (s.drop ((j0 + 1) * k)) r (List.replicate k true) (List.replicate rem true)
              (haltList M.tm (List.map M.outputAlphabet.invFun [R' (x, w)])))) =
            some { l := some (.inr .dInp), var := (M.tm.initialState, none, none),
                   stk := mk M.tm [] (delimit (bitEncode x)).reverse [] []
                     (s.drop ((j0 + 1) * k)) [] r [] [] [] (List.replicate k true) []
                     (List.replicate rem true) [] [] [] (fun _ => []) } := by
          simpa only [hR, List.map_cons, List.map_nil] using h9
        rw [h9']
        exact h10
    | false =>
      simp only [hR, Bool.false_eq_true, ↓reduceIte] at h9
      obtain ⟨stRest, hstRest, h10⟩ := ih (j0 + 1)
      refine ⟨stRest + 1 + mM + (enc.reverse.length + 1) + ((r.take k).reverse.length + 1) +
          (k + 1) + (k + 1) + ((delimit (bitEncode x)).length + 1) +
          ((delimit (bitEncode x)).reverse.length + 1) + 1, ?_, ?_⟩
      · simp only [List.length_reverse, List.length_take]
        have hmul : (rem + 1) * (3 * k + 3 * L + 15 + M.time.eval L) =
            rem * (3 * k + 3 * L + 15 + M.time.eval L) + (3 * k + 3 * L + 15 + M.time.eval L) := by
          ring
        omega
      · rw [hrange, hR]; simp only [Bool.not_false, Bool.true_and]
        rw [Function.iterate_add_apply, Function.iterate_one, h1,
          Function.iterate_add_apply, h2, Function.iterate_add_apply, h3,
          Function.iterate_add_apply, h4, Function.iterate_add_apply, h5,
          Function.iterate_add_apply, h6, Function.iterate_add_apply, h7,
          Function.iterate_add_apply, h8, Function.iterate_add_apply, Function.iterate_one]
        have h9' : flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step
            (some (lC M.tm p M.inputAlphabet M.outputAlphabet (delimit (bitEncode x)).reverse
              (s.drop ((j0 + 1) * k)) r (List.replicate k true) (List.replicate rem true)
              (haltList M.tm (List.map M.outputAlphabet.invFun [R' (x, w)])))) =
            some { l := some (.inr .jLoop), var := (M.tm.initialState, none, none),
                   stk := mk M.tm [] (delimit (bitEncode x)).reverse [] []
                     (s.drop ((j0 + 1) * k)) [] r [] [] [] (List.replicate k true) []
                     (List.replicate rem true) [] [] [] (fun _ => []) } := by
          simpa only [hR, List.map_cons, List.map_nil] using h9
        rw [h9']
        exact h10

end OMA.PeqBPPR4H2R1H2

open OMA.PeqBPPR4H2R1H2 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1.H2 := by
  intro p R' ⟨M⟩
  let B : Polynomial ℕ := p.comp (X + 1)
  let T : Polynomial ℕ :=
    C (p.natDegree + 1) * (B * (2 * X + 5) + 4) +
    (B + 1) * (3 * B + 3 * X + 15 + M.time) + 10 * X + 40
  refine ⟨{
    tm := N M.tm p M.inputAlphabet M.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := T
    outputsFun := fun zr => ?_
  }⟩
  rcases zr with ⟨z, r⟩
  change TM2OutputsInTime (N M.tm p M.inputAlphabet M.outputAlphabet)
    (List.map id (delimit (bitEncode z) ++ bitEncode r))
    (some (List.map M.outputAlphabet.invFun
      [match undelimit z with
       | none => false
       | some (x, s) =>
         (List.range (p.eval x.length + 1)).all fun j =>
           !R' (x, List.zipWith Bool.xor (r.take (p.eval x.length))
             ((s.drop (j * p.eval x.length)).take (p.eval x.length)))]))
    (T.eval (delimit (bitEncode z) ++ bitEncode r).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ T.eval (delimit (bitEncode z) ++ bitEncode r).length,
      (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[n]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode r))) =
      some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
        (List.map M.outputAlphabet.invFun
          [match undelimit z with
           | none => false
           | some (x, s) =>
             (List.range (p.eval x.length + 1)).all fun j =>
               !R' (x, List.zipWith Bool.xor (r.take (p.eval x.length))
                 ((s.drop (j * p.eval x.length)).take (p.eval x.length)))])) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N M.tm p M.inputAlphabet M.outputAlphabet)
      (delimit (bitEncode z) ++ bitEncode r) =
      { l := some (.inr .px), var := (M.tm.initialState, none, none),
        stk := mk M.tm (delimit (bitEncode z) ++ bitEncode r) [] [] [] [] [] [] [] [] [] [] [] []
          [] [] [] (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  set L := (delimit (bitEncode z) ++ bitEncode r).length with hLdef
  have hL : L = 6 * z.length + 1 + 3 * r.length := by
    simp only [hLdef, List.length_append, length_delimit, len_bitEncode_list]; omega
  have hT : T.eval L =
      (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) +
      (p.eval (L + 1) + 1) * (3 * p.eval (L + 1) + 3 * L + 15 + M.time.eval L) + 10 * L + 40 := by
    simp only [T, B, eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_one, eval_ofNat]
  cases hu : undelimit z with
  | none =>
    obtain ⟨stX, xc', nS', hstX, hxc', hnS', h1⟩ :=
      run_px_none M.tm p M.inputAlphabet M.outputAlphabet z (bitEncode r) [] [] hu
    obtain ⟨stD, hstD, h2⟩ := run_dLoop M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode r) xc' [] [] [] [] nS' [] []
    have hrun : (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[stD + stX]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode r))) =
        some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (List.map M.outputAlphabet.invFun [false])) := by
      rw [hinit, Function.iterate_add_apply, h1]
      change _ = some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet) [M.outputAlphabet.symm false]); exact h2
    refine ⟨_, ?_, hrun⟩
    simp only [List.length_nil, add_zero, len_bitEncode_list] at hxc' hnS' hstD
    rw [hT]; omega
  | some xs =>
    rcases xs with ⟨x, s⟩
    have hz : z = delimit x ++ s := undelimit_eq_some_iff z x s hu
    have hzLen : z.length = 2 * x.length + 1 + s.length := by
      rw [hz]; simp [length_delimit]
    have h1 := run_px_some M.tm p M.inputAlphabet M.outputAlphabet x s (bitEncode r) [] []
    simp only [List.append_nil] at h1
    have h2 := run_ps M.tm p M.inputAlphabet M.outputAlphabet s (bitEncode r)
      (delimit (bitEncode x)).reverse [] (List.replicate x.length true)
    simp only [List.append_nil] at h2
    have h3 := run_pr M.tm p M.inputAlphabet M.outputAlphabet r
      (delimit (bitEncode x)).reverse s.reverse [] (List.replicate x.length true)
    simp only [List.append_nil] at h3
    have h4 := run_revS M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse s.reverse [] r.reverse (List.replicate x.length true)
    simp only [List.reverse_reverse, List.append_nil] at h4
    have h5 := run_revR M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse s r.reverse [] (List.replicate x.length true)
    simp only [List.reverse_reverse, List.append_nil] at h5
    obtain ⟨stH, hstH, h6⟩ := run_horner_from M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse s r x.length p.natDegree le_rfl
    simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at h6
    have h7 := run_drainN M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse s r (List.replicate x.length true)
      (List.replicate (p.eval x.length) true)
    simp only [List.length_replicate] at h7
    have h8 := run_prepK M.tm p M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x)).reverse s r (p.eval x.length) 0 1
    simp only [List.replicate_zero, List.replicate_one, Nat.add_zero] at h8
    obtain ⟨stJ, hstJ, h9⟩ := run_jLoop R' M p x s r (p.eval x.length) L (by omega)
      (p.eval x.length + 1) 0
    simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at h9
    have hrun : (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[
        stJ + (p.eval x.length + 1) + (x.length + 1) + stH + (r.reverse.length + 1) +
        (s.reverse.length + 1) + (r.length + 1) + (s.length + 1) + (x.length + 1)]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode r))) =
        some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (List.map M.outputAlphabet.invFun
            [(List.range (p.eval x.length + 1)).all fun j =>
              !R' (x, List.zipWith Bool.xor (r.take (p.eval x.length))
                ((s.drop (j * p.eval x.length)).take (p.eval x.length)))])) := by
      rw [hinit, hz, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
        Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
        Function.iterate_add_apply, h7, Function.iterate_add_apply, h8]
      change _ = some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet) [M.outputAlphabet.symm _]); exact h9
    refine ⟨_, ?_, hrun⟩
    have hpe : p.eval x.length ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
    have hpe1 : p.eval (x.length + 1) ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
    have hstH_le : stH ≤ p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + 1 := by
      have hmul1 : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (L + 1) * (2 * L + 5) :=
        Nat.mul_le_mul hpe1 (by omega)
      have hmul2 : p.natDegree * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
          p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsplitH : (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) =
        p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + (p.eval (L + 1) * (2 * L + 5) + 4) := by
      ring
    have hpe_mul : 3 * p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 5) := by
      have : p.eval (L + 1) * 3 ≤ p.eval (L + 1) * (2 * L + 5) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hJ_mul : (p.eval x.length + 1) * (3 * p.eval x.length + 3 * L + 15 + M.time.eval L) ≤
        (p.eval (L + 1) + 1) * (3 * p.eval (L + 1) + 3 * L + 15 + M.time.eval L) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hdxLen : (delimit (bitEncode x)).length = 6 * x.length + 1 := by
      simp [length_delimit, len_bitEncode_list]; omega
    simp only [List.length_reverse] at hstJ ⊢
    rw [hT, hsplitH]
    omega

