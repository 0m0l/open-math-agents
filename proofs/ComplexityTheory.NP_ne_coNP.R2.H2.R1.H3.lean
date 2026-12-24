import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1

-- Step ComplexityTheory.NP_ne_coNP.R2.H2.R1.H3: Unpadding co-verifier is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPnecoNPR2H2R1H3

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

private lemma undelimit_cases (u : List Bool) :
    (∃ v pad, u = delimit v ++ pad ∧ undelimit u = some (v, pad)) ∨
    (undelimit u = none ∧ ∃ v, u = dPref v ∨ u = dPref v ++ [true]) := by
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
          rcases ih r₂.length hlt r₂ rfl with ⟨v, pad, rfl, hu⟩ | ⟨hu, v, rfl | rfl⟩
          · refine Or.inl ⟨b₂ :: v, pad, rfl, ?_⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: v, Or.inl rfl⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: v, Or.inr rfl⟩
            simp [undelimit, hu]

private inductive Aux
  | inp | acc | eStk | pLen | vRev | vLen | nStk | bud | tmp | nTmp
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .eStk, .pLen, .vRev, .vLen, .nStk, .bud, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (q : Polynomial ℕ)
  | px | pv | ppad | powLoop | halve | restP
  | hAdd (j : Fin (q.natDegree + 1))
  | hMulMove (j : Fin q.natDegree)
  | hMulOuter (j : Fin q.natDegree)
  | hMulCopy (j : Fin q.natDegree)
  | hMulRest (j : Fin q.natDegree)
  | drainN | cmpV | drainB | revV1 | revV2 | mvM
  | dInp | dAcc | dE | dP | dVR | dVL | dN | dB | dT | dNT
  deriving DecidableEq

private def phEquiv (q : Polynomial ℕ) :
    Ph q ≃ Fin 22 ⊕ Fin (q.natDegree + 1) ⊕ (Fin 4 × Fin q.natDegree) where
  toFun
    | .px => .inl 0
    | .pv => .inl 1
    | .ppad => .inl 2
    | .powLoop => .inl 3
    | .halve => .inl 4
    | .restP => .inl 5
    | .drainN => .inl 6
    | .cmpV => .inl 7
    | .drainB => .inl 8
    | .revV1 => .inl 9
    | .revV2 => .inl 10
    | .mvM => .inl 11
    | .dInp => .inl 12
    | .dAcc => .inl 13
    | .dE => .inl 14
    | .dP => .inl 15
    | .dVR => .inl 16
    | .dVL => .inl 17
    | .dN => .inl 18
    | .dB => .inl 19
    | .dT => .inl 20
    | .dNT => .inl 21
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j))
    | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j))
    | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .pv
    | .inl ⟨2, _⟩ => .ppad
    | .inl ⟨3, _⟩ => .powLoop
    | .inl ⟨4, _⟩ => .halve
    | .inl ⟨5, _⟩ => .restP
    | .inl ⟨6, _⟩ => .drainN
    | .inl ⟨7, _⟩ => .cmpV
    | .inl ⟨8, _⟩ => .drainB
    | .inl ⟨9, _⟩ => .revV1
    | .inl ⟨10, _⟩ => .revV2
    | .inl ⟨11, _⟩ => .mvM
    | .inl ⟨12, _⟩ => .dInp
    | .inl ⟨13, _⟩ => .dAcc
    | .inl ⟨14, _⟩ => .dE
    | .inl ⟨15, _⟩ => .dP
    | .inl ⟨16, _⟩ => .dVR
    | .inl ⟨17, _⟩ => .dVL
    | .inl ⟨18, _⟩ => .dN
    | .inl ⟨19, _⟩ => .dB
    | .inl ⟨20, _⟩ => .dT
    | .inl ⟨21, _⟩ => .dNT
    | .inl ⟨_ + 22, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j
    | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j
    | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
    | .inr (.inr (⟨_ + 4, h⟩, _)) => absurd h (by omega)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (q : Polynomial ℕ) : Fintype (Ph q) :=
  Fintype.ofEquiv _ (phEquiv q).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) (q : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M q s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M q s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M q s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M q s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M q s₁) (lS M q s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def pushMany (M : FinTM2) (q : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushMany M q k n s)

private def prg (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph q → TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool)
  | .inl l => lS M q (M.m l)
  | .inr .px =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .push (.inl .nStk) (fun _ => true) <|
         pushMany M q .eStk c
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .px))
        (.push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         pushMany M q .eStk c
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .pv))
  | .inr .pv =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.pop (.inl .inp) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2 == some true)
              (.pop (.inl .inp) (fun v o => (v.1, o)) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .push (.inl .vRev) (fun _ => true) <|
               .push (.inl .vRev) (fun v => v.2.getD false) <|
               .push (.inl .vRev) (fun _ => false) <|
               .push (.inl .vLen) (fun _ => true) <|
               .load (fun v => (v.1, none)) <|
               .goto fun _ => .inr .pv)
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .ppad))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp)
  | .inr .ppad =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun _ => true) <|
            .push (.inl .acc) (fun _ => false) <|
            .push (.inl .pLen) (fun _ => true) <|
            .push (.inl .nStk) (fun _ => true) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .ppad)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .powLoop)
  | .inr .powLoop =>
    .pop (.inl .eStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .halve)
        (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2.isSome)
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp)
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
  | .inr .halve =>
    .pop (.inl .pLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.push (.inl .tmp) (fun _ => true) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .halve)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .restP)
  | .inr .restP =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .pLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restP)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .powLoop)
  | .inr (.hAdd j) =>
    pushMany M q .bud (q.coeff (q.natDegree - j.val)) <|
      if h : j.val < q.natDegree then
        .goto fun _ => .inr (.hMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainN
  | .inr (.hMulMove j) =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulMove j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulOuter j))
  | .inr (.hMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopy j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulRest j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulOuter j))
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainN)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cmpV)
  | .inr .cmpV =>
    .pop (.inl .vLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .bud) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cmpV)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainB)
  | .inr .drainB =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainB)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .revV1)
  | .inr .revV1 =>
    .pop (.inl .vRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .revV1)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .revV2)
  | .inr .revV2 =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .acc) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .revV2)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .mvM)
  | .inr .mvM =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mvM)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inl M.main)
  | .inr .dInp =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dAcc)
  | .inr .dAcc =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dAcc)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dE)
  | .inr .dE =>
    .pop (.inl .eStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dE)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dP)
  | .inr .dP =>
    .pop (.inl .pLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dP)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dVR)
  | .inr .dVR =>
    .pop (.inl .vRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dVR)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dVL)
  | .inr .dVL =>
    .pop (.inl .vLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dVL)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dN)
  | .inr .dN =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dN)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dB)
  | .inr .dB =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dB)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dT)
  | .inr .dT =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dT)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dNT)
  | .inr .dNT =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dNT)
        (.push (.inr M.k₁) (fun _ => eOut.symm false) <|
         .load (fun v => (v.1, none)) <|
         .halt)

private def N (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph q
    main := .inr .px
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M c q eIn eOut }

private def mk (M : FinTM2) (i a e pl vr vl n b t nt : List Bool)
    (S : ∀ k : M.K, List (M.Γ k)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .eStk => e
  | .inl .pLen => pl
  | .inl .vRev => vr
  | .inl .vLen => vl
  | .inl .nStk => n
  | .inl .bud => b
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inr k => S k

private def lC (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (cfg : M.Cfg) : (N M c q eIn eOut).Cfg where
  l := cfg.l.map Sum.inl
  var := (cfg.var, none)
  stk := mk M [] [] [] [] [] [] [] [] [] [] cfg.stk

private lemma stepAux_lS (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (lS M q s) (v, none) (mk M [] [] [] [] [] [] [] [] [] [] S) =
      lC M c q eIn eOut (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] [] [] [] [] [] [] [] [] [] S) (.inr k) (f v :: S k) =
        mk M [] [] [] [] [] [] [] [] [] [] (update S k (f v :: S k)) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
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
      · by_cases hx : x = k
        · subst hx; simp [mk, update]
        · simp [mk, update, hx]
    rw [hstk]; exact ih v (update S k (f v :: S k))
  | peek k f s ih => dsimp only [lS, TM2.stepAux, mk]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] [] [] [] [] [] [] [] [] [] S) (.inr k) (S k).tail =
        mk M [] [] [] [] [] [] [] [] [] [] (update S k (S k).tail) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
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
      · by_cases hx : x = k
        · subst hx; simp [mk, update]
        · simp [mk, update, hx]
    rw [hstk]; exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih => dsimp only [lS, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    dsimp only [lS, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma iter_lC (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (t : ℕ) (cfg cfg' : M.Cfg),
      (flip bind M.step)^[t] (some cfg) = some cfg' →
      (flip bind (N M c q eIn eOut).step)^[t] (some (lC M c q eIn eOut cfg)) =
        some (lC M c q eIn eOut cfg') := by
  intro t; induction t with
  | zero => intro cfg cfg' h; cases h; rfl
  | succ t ih =>
    intro cfg cfg' h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, var, stk⟩
    · simp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step] at h
      have hnone : ∀ n : ℕ, (flip bind M.step)^[n] none = none := by
        intro n; induction n with | zero => rfl | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      erw [hnone] at h; cases h
    · have hstep : flip bind M.step (some ⟨some l, var, stk⟩) = some (TM2.stepAux (M.m l) var stk) := rfl
      have hstepN : flip bind (N M c q eIn eOut).step (some (lC M c q eIn eOut ⟨some l, var, stk⟩)) =
          some (lC M c q eIn eOut (TM2.stepAux (M.m l) var stk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg, Option.map]
        exact congrArg some (stepAux_lS M c q eIn eOut (M.m l) var stk)
      rw [hstep] at h; rw [hstepN]; exact ih _ _ h

private lemma stepAux_pushMany_e (M : FinTM2) (q : Polynomial ℕ)
    (i a e pl vr vl n b t nt : List Bool) (S : ∀ k : M.K, List (M.Γ k))
    (v : M.σ × Option Bool) (m : ℕ) (s : TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool)) :
    TM2.stepAux (pushMany M q .eStk m s) v (mk M i a e pl vr vl n b t nt S) =
      TM2.stepAux s v (mk M i a (List.replicate m true ++ e) pl vr vl n b t nt S) := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hstk : update (mk M i a e pl vr vl n b t nt S) (.inl .eStk) (true :: e) =
        mk M i a (true :: e) pl vr vl n b t nt S := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hstk, ih (true :: e)]
    congr 1; funext x
    rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma stepAux_pushMany_b (M : FinTM2) (q : Polynomial ℕ)
    (i a e pl vr vl n b t nt : List Bool) (S : ∀ k : M.K, List (M.Γ k))
    (v : M.σ × Option Bool) (m : ℕ) (s : TM2.Stmt (G M) (M.Λ ⊕ Ph q) (M.σ × Option Bool)) :
    TM2.stepAux (pushMany M q .bud m s) v (mk M i a e pl vr vl n b t nt S) =
      TM2.stepAux s v (mk M i a e pl vr vl n (List.replicate m true ++ b) t nt S) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hstk : update (mk M i a e pl vr vl n b t nt S) (.inl .bud) (true :: b) =
        mk M i a e pl vr vl n (true :: b) t nt S := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hstk, ih (true :: b)]
    congr 1; funext x
    rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x rest a : List Bool) (e n : ℕ) :
    (flip bind (N M c q eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode x) ++ rest) a (List.replicate e true) [] [] []
                (List.replicate n true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr .pv), var := (M.initialState, none),
             stk := mk M rest ((dPref (bitEncode (delimit x))).reverse ++ a)
               (List.replicate (e + c * x.length + c) true) [] [] []
               (List.replicate (n + 2 * x.length + 1) true) [] [] [] (fun _ => []) } := by
  induction x generalizing a e n with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some
    refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M rest (false :: true :: false :: true :: true :: true :: a)
      (List.replicate e true) [] [] [] (List.replicate (n + 1) true) [] [] [] (fun _ => []))).trans ?_
    · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    · erw [stepAux_pushMany_e]
      dsimp only [TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      · rfl
      · rw [← List.replicate_add]; simp [Nat.add_comm]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (b :: xs)) ++ rest =
        true :: true :: true :: b :: true :: false :: (delimit (bitEncode xs) ++ rest) := rfl
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (b :: xs)) ++ rest) a (List.replicate e true) [] [] []
                  (List.replicate n true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode xs) ++ rest)
                 (false :: true :: b :: true :: true :: true ::
                  false :: true :: true :: true :: true :: true :: a)
                 (List.replicate (e + c) true) [] [] []
                 (List.replicate (n + 2) true) [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some
      refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M (delimit (bitEncode xs) ++ rest)
        (false :: true :: b :: true :: true :: true ::
         false :: true :: true :: true :: true :: true :: a)
        (List.replicate e true) [] [] [] (List.replicate (n + 2) true) [] [] [] (fun _ => []))).trans ?_
      · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
          simp [mk, update, List.replicate_succ]
      · erw [stepAux_pushMany_e]
        dsimp only [TM2.stepAux]
        apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
        all_goals simp only [mk]
        rw [← List.replicate_add, Nat.add_comm]
    rw [h1, ih _ (e + c) (n + 2)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (dPref (bitEncode (delimit (b :: xs)))).reverse =
          (dPref (bitEncode (delimit xs))).reverse ++
          [false, true, b, true, true, true, false, true, true, true, true, true] := by
        change (true :: true :: true :: true :: true :: false ::
          true :: true :: true :: b :: true :: false ::
          dPref (bitEncode (delimit xs))).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      simp [hrev, List.append_assoc]
    · have hring : e + c + c * xs.length + c = e + c * (xs.length + 1) + c := by ring
      rw [hring]
    · have hring : n + 2 + 2 * xs.length + 1 = n + 2 * (xs.length + 1) + 1 := by ring
      rw [hring]

private lemma run_pv_dPref (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (v rest a e vr n : List Bool) (vl : ℕ) :
    (flip bind (N M c q eIn eOut).step)^[v.length]
      (some { l := some (.inr .pv), var := (M.initialState, none),
              stk := mk M (bitEncode (dPref v) ++ rest) a e [] vr (List.replicate vl true) n [] [] [] (fun _ => []) }) =
      some { l := some (.inr .pv), var := (M.initialState, none),
             stk := mk M rest a e [] ((bitEncode v).reverse ++ vr)
               (List.replicate (vl + v.length) true) n [] [] [] (fun _ => []) } := by
  induction v generalizing vr vl with
  | nil => simp [dPref]; rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hpref : bitEncode (dPref (b :: bs)) ++ rest =
        true :: true :: false :: true :: b :: false :: (bitEncode (dPref bs) ++ rest) := rfl
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .pv), var := (M.initialState, none),
                stk := mk M (bitEncode (dPref (b :: bs)) ++ rest) a e [] vr (List.replicate vl true) n [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pv), var := (M.initialState, none),
               stk := mk M (bitEncode (dPref bs) ++ rest) a e [] (false :: b :: true :: vr)
                 (List.replicate (vl + 1) true) n [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (false :: b :: true :: vr) (vl + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (bitEncode (b :: bs)).reverse = (bitEncode bs).reverse ++ [false, b, true] := by
        change (true :: b :: false :: bitEncode bs).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      simp [hrev, List.append_assoc]
    · simp [Nat.add_comm, Nat.add_left_comm]

private lemma run_pv_ok (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (v pad a e n : List Bool) :
    (flip bind (N M c q eIn eOut).step)^[v.length + 1]
      (some { l := some (.inr .pv), var := (M.initialState, none),
              stk := mk M (bitEncode (delimit v ++ pad)) a e [] [] [] n [] [] [] (fun _ => []) }) =
      some { l := some (.inr .ppad), var := (M.initialState, none),
             stk := mk M (bitEncode pad) a e [] (bitEncode v).reverse (List.replicate v.length true) n [] [] [] (fun _ => []) } := by
  have henc : bitEncode (delimit v ++ pad) =
      bitEncode (dPref v) ++ (true :: false :: false :: bitEncode pad) := by
    have hdv : delimit v = dPref v ++ [false] := by
      rw [← List.append_nil v, delimit_append]; simp [delimit]
    rw [bitEncode_append, hdv, bitEncode_append, List.append_assoc]; rfl
  rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
  have h0 := run_pv_dPref M c q eIn eOut v (true :: false :: false :: bitEncode pad) a e [] n 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
  rw [h0]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
    mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma run_pv_none (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (u v a e n : List Bool) (hu : u = dPref v ∨ u = dPref v ++ [true]) :
    (flip bind (N M c q eIn eOut).step)^[v.length + 1]
      (some { l := some (.inr .pv), var := (M.initialState, none),
              stk := mk M (bitEncode u) a e [] [] [] n [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none),
             stk := mk M [] a e [] (bitEncode v).reverse (List.replicate v.length true) n [] [] [] (fun _ => []) } := by
  rcases hu with rfl | rfl
  · rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_pv_dPref M c q eIn eOut v [] a e [] n 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  · have henc : bitEncode (dPref v ++ [true]) = bitEncode (dPref v) ++ [true, true, false] := by
      rw [bitEncode_append]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_pv_dPref M c q eIn eOut v [true, true, false] a e [] n 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, beq_self_eq_true, cond_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma run_ppad_allTrue (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (e vr vl : List Bool) :
    ∀ (k pl n : ℕ) (a : List Bool), (flip bind (N M c q eIn eOut).step)^[k + 1]
      (some { l := some (.inr .ppad), var := (M.initialState, none),
              stk := mk M (bitEncode (List.replicate k true)) a e (List.replicate pl true) vr vl
                (List.replicate n true) [] [] [] (fun _ => []) }) =
      some { l := some (.inr .powLoop), var := (M.initialState, none),
             stk := mk M [] (false :: (dPref (bitEncode (List.replicate k true))).reverse ++ a) e
               (List.replicate (k + pl) true) vr vl (List.replicate (k + n) true) [] [] [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro pl n a; rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode (List.replicate 0 true) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> (simp [mk, update]; try rfl)
  | succ k ih =>
    intro pl n a; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : bitEncode (List.replicate (k + 1) true) =
        true :: true :: false :: bitEncode (List.replicate k true) := rfl
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .ppad), var := (M.initialState, none),
                stk := mk M (bitEncode (List.replicate (k + 1) true)) a e (List.replicate pl true) vr vl
                  (List.replicate n true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .ppad), var := (M.initialState, none),
               stk := mk M (bitEncode (List.replicate k true))
                 (false :: true :: true :: true :: true :: true :: a) e
                 (List.replicate (pl + 1) true) vr vl (List.replicate (n + 1) true) [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (pl + 1) (n + 1) (false :: true :: true :: true :: true :: true :: a)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (dPref (bitEncode (List.replicate (k + 1) true))).reverse =
          (dPref (bitEncode (List.replicate k true))).reverse ++ [false, true, true, true, true, true] := by
        change (true :: true :: true :: true :: true :: false ::
          dPref (bitEncode (List.replicate k true))).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      simp [hrev, List.append_assoc]
    · simp [Nat.add_comm, Nat.add_left_comm]
    · simp [Nat.add_comm, Nat.add_left_comm]

private lemma run_ppad_hasFalse (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pad a e vr vl : List Bool) (n0 : ℕ) (hnot : pad ≠ List.replicate pad.length true) :
    ∃ (steps : ℕ) (i' a' pl' n' : List Bool),
      steps ≤ pad.length + 1 ∧ i'.length ≤ 3 * pad.length ∧
      a'.length ≤ 6 * pad.length + a.length ∧ pl'.length ≤ pad.length ∧ n'.length ≤ pad.length + n0 ∧
      (flip bind (N M c q eIn eOut).step)^[steps]
        (some { l := some (.inr .ppad), var := (M.initialState, none),
                stk := mk M (bitEncode pad) a e [] vr vl (List.replicate n0 true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .dInp), var := (M.initialState, none),
               stk := mk M i' a' e pl' vr vl n' [] [] [] (fun _ => []) } := by
  have hgen : ∀ (p : List Bool) (a : List Bool) (pl n : ℕ), p ≠ List.replicate p.length true →
      ∃ (steps : ℕ) (i' a' pl' n' : List Bool),
        steps ≤ p.length ∧ i'.length ≤ 3 * p.length ∧
        a'.length ≤ 6 * p.length + a.length ∧ pl'.length ≤ p.length + pl ∧ n'.length ≤ p.length + n ∧
        (flip bind (N M c q eIn eOut).step)^[steps]
          (some { l := some (.inr .ppad), var := (M.initialState, none),
                  stk := mk M (bitEncode p) a e (List.replicate pl true) vr vl (List.replicate n true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none),
                 stk := mk M i' a' e pl' vr vl n' [] [] [] (fun _ => []) } := by
    intro p; induction p with
    | nil => intro _ _ _ h; exact absurd rfl h
    | cons b bs ih =>
      intro a pl n hne
      cases b with
      | false =>
        refine ⟨1, bitEncode bs, a, List.replicate pl true, List.replicate n true,
          by simp, by rw [len_bitEncode_list]; simp, by simp, by simp, by simp, ?_⟩
        rw [Function.iterate_one]
        have hpref : bitEncode (false :: bs) = true :: false :: false :: bitEncode bs := rfl
        rw [hpref]
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      | true =>
        have hne' : bs ≠ List.replicate bs.length true := by
          intro heq; apply hne; rw [List.length_cons, List.replicate_succ, ← heq]
        obtain ⟨s, i', a', pl', n', hs, hi', ha', hpl', hn', hrun⟩ :=
          ih (false :: true :: true :: true :: true :: true :: a) (pl + 1) (n + 1) hne'
        refine ⟨s + 1, i', a', pl', n', by simp; omega, by simp; omega, by simp at ha' ⊢; omega,
          by simp; omega, by simp; omega, ?_⟩
        rw [Function.iterate_succ_apply]
        have hpref : bitEncode (true :: bs) = true :: true :: false :: bitEncode bs := rfl
        have h1 : flip bind (N M c q eIn eOut).step
            (some { l := some (.inr .ppad), var := (M.initialState, none),
                    stk := mk M (bitEncode (true :: bs)) a e (List.replicate pl true) vr vl (List.replicate n true) [] [] [] (fun _ => []) }) =
            some { l := some (.inr .ppad), var := (M.initialState, none),
                   stk := mk M (bitEncode bs) (false :: true :: true :: true :: true :: true :: a) e
                     (List.replicate (pl + 1) true) vr vl (List.replicate (n + 1) true) [] [] [] (fun _ => []) } := by
          rw [hpref]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.head?, List.tail, beq_self_eq_true, cond_true]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
            simp [mk, update, List.replicate_succ]
        rw [h1]; exact hrun
  obtain ⟨s, i', a', pl', n', hs, hi', ha', hpl', hn', hrun⟩ := hgen pad a 0 n0 hnot
  exact ⟨s, i', a', pl', n', by omega, hi', ha', by omega, hn', hrun⟩

private lemma run_halve_even (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a e vr vl n : List Bool) :
    ∀ (k t : ℕ), (flip bind (N M c q eIn eOut).step)^[k + 1]
      (some { l := some (.inr .halve), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate (2 * k) true) vr vl n [] (List.replicate t true) [] (fun _ => []) }) =
      some { l := some (.inr .restP), var := (M.initialState, none),
             stk := mk M [] a e [] vr vl n [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro t; rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h2k : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .halve), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate (2 * (k + 1)) true) vr vl n [] (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (2 * k) true) vr vl n [] (List.replicate (t + 1) true) [] (fun _ => []) } := by
      rw [h2k]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_halve_odd (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a e vr vl n : List Bool) :
    ∀ (k t : ℕ), (flip bind (N M c q eIn eOut).step)^[k + 1]
      (some { l := some (.inr .halve), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate (2 * k + 1) true) vr vl n [] (List.replicate t true) [] (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none),
             stk := mk M [] a e [] vr vl n [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro t; rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_succ, List.replicate_zero, List.head?, List.tail, Option.isSome,
      cond_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .halve), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate (2 * (k + 1) + 1) true) vr vl n [] (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (2 * k + 1) true) vr vl n [] (List.replicate (t + 1) true) [] (fun _ => []) } := by
      rw [h2k]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restP (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a e vr vl n : List Bool) :
    ∀ (t pl : ℕ), (flip bind (N M c q eIn eOut).step)^[t + 1]
      (some { l := some (.inr .restP), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate pl true) vr vl n [] (List.replicate t true) [] (fun _ => []) }) =
      some { l := some (.inr .powLoop), var := (M.initialState, none),
             stk := mk M [] a e (List.replicate (t + pl) true) vr vl n [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro pl; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ t ih =>
    intro pl; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .restP), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate pl true) vr vl n [] (List.replicate (t + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr .restP), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (pl + 1) true) vr vl n [] (List.replicate t true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (pl + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_powLoop (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr vl n : List Bool) :
    ∀ (e pl : ℕ),
      (pl = 2 ^ e →
        ∃ steps ≤ 2 * pl + 3 * e + 1,
          (flip bind (N M c q eIn eOut).step)^[steps]
            (some { l := some (.inr .powLoop), var := (M.initialState, none),
                    stk := mk M [] a (List.replicate e true) (List.replicate pl true) vr vl n [] [] [] (fun _ => []) }) =
            some { l := some (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none),
                   stk := mk M [] a [] [] vr vl n [] [] [] (fun _ => []) }) ∧
      (pl ≠ 2 ^ e →
        ∃ (steps : ℕ) (e' pl' t' : List Bool),
          steps ≤ 2 * pl + 3 * e + 1 ∧ e'.length ≤ e ∧ pl'.length ≤ pl ∧ t'.length ≤ pl ∧
          (flip bind (N M c q eIn eOut).step)^[steps]
            (some { l := some (.inr .powLoop), var := (M.initialState, none),
                    stk := mk M [] a (List.replicate e true) (List.replicate pl true) vr vl n [] [] [] (fun _ => []) }) =
            some { l := some (.inr .dInp), var := (M.initialState, none),
                   stk := mk M [] a e' pl' vr vl n [] t' [] (fun _ => []) }) := by
  intro e; induction e with
  | zero =>
    intro pl; constructor
    · intro h; subst h; refine ⟨1, by omega, ?_⟩
      rw [pow_zero, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
        cond_true, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    · intro hne; cases pl with
      | zero =>
        refine ⟨1, [], [], [], by omega, by simp, by simp, by simp, ?_⟩
        rw [Function.iterate_one]
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      | succ pl' =>
        cases pl' with
        | zero => exact absurd rfl hne
        | succ pl'' =>
          refine ⟨1, [], List.replicate pl'' true, [], by omega, by simp, by simp; omega, by simp, ?_⟩
          rw [Function.iterate_one]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
            cond_true, cond_false]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ e ih =>
    intro pl
    have hstep : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .powLoop), var := (M.initialState, none),
                stk := mk M [] a (List.replicate (e + 1) true) (List.replicate pl true) vr vl n [] [] [] (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a (List.replicate e true) (List.replicate pl true) vr vl n [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    constructor
    · intro h
      have hpl : pl = 2 * 2 ^ e := by rw [h, pow_succ]; ring
      have hh := run_halve_even M c q eIn eOut a (List.replicate e true) vr vl n (2 ^ e) 0
      simp only [List.replicate_zero, Nat.add_zero] at hh
      have hr := run_restP M c q eIn eOut a (List.replicate e true) vr vl n (2 ^ e) 0
      simp only [List.replicate_zero, Nat.add_zero] at hr
      obtain ⟨sRest, hsRest, hrunRest⟩ := (ih (2 ^ e)).1 rfl
      refine ⟨sRest + (2 ^ e + 1) + (2 ^ e + 1) + 1, by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one, hstep, hpl,
          Function.iterate_add_apply, hh, Function.iterate_add_apply, hr, hrunRest]
    · intro hne
      rcases Nat.even_or_odd pl with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hpl : pl = 2 * k := by omega
        have hk_ne : k ≠ 2 ^ e := by intro heq; apply hne; rw [hpl, heq, pow_succ]; ring
        have hh := run_halve_even M c q eIn eOut a (List.replicate e true) vr vl n k 0
        simp only [List.replicate_zero, Nat.add_zero] at hh
        have hr := run_restP M c q eIn eOut a (List.replicate e true) vr vl n k 0
        simp only [List.replicate_zero, Nat.add_zero] at hr
        obtain ⟨sRest, e', pl', t', hsRest, he', hpl', ht', hrunRest⟩ := (ih k).2 hk_ne
        refine ⟨sRest + (k + 1) + (k + 1) + 1, e', pl', t', by omega, by omega, by omega, by omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, hstep, hpl,
            Function.iterate_add_apply, hh, Function.iterate_add_apply, hr, hrunRest]
      · have hh := run_halve_odd M c q eIn eOut a (List.replicate e true) vr vl n k 0
        simp only [List.replicate_zero, Nat.add_zero] at hh
        refine ⟨(k + 1) + 1, List.replicate e true, [], List.replicate k true,
          by omega, by simp, by simp, by simp; omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, hstep, hk, hh]

private def horner (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => horner p n k * n + p.coeff (p.natDegree - k)

private lemma horner_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
      horner p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i := by
  intro k; induction k with
  | zero => intro _; simp [horner]
  | succ k ih =>
    intro hk; rw [horner, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_zero]; congr 1
    · apply Finset.sum_congr rfl; intro i _; rw [mul_assoc, pow_succ]; congr 2; omega
    · congr 1; omega

private lemma horner_eval (p : Polynomial ℕ) (n : ℕ) :
    horner p n (p.natDegree + 1) = p.eval n := by
  rw [horner_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _; simp

private lemma horner_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    horner p n k ≤ p.eval (n + 1) := by
  rw [horner_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * n ^ i ≤
      ∑ i ∈ Finset.range k, p.coeff (p.natDegree + 1 - k + i) * (n + 1) ^ (p.natDegree + 1 - k + i) := by
    apply Finset.sum_le_sum; intro i _; apply Nat.mul_le_mul_left
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i _))
  refine le_trans h1 ?_
  set off := p.natDegree + 1 - k
  have hsub : (Finset.range k).image (fun i => off + i) ⊆ Finset.range (p.natDegree + 1) := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega
  have hinj : Set.InjOn (fun i => off + i) (Finset.range k) := fun a _ b _ h => by dsimp only at h; omega
  have himg : ∑ i ∈ (Finset.range k).image (fun i => off + i), p.coeff i * (n + 1) ^ i =
      ∑ i ∈ Finset.range k, p.coeff (off + i) * (n + 1) ^ (off + i) := Finset.sum_image hinj
  rw [← himg]; exact Finset.sum_le_sum_of_subset hsub

private lemma run_hMulMove (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (j : Fin q.natDegree) (a vr vl : List Bool) (n : ℕ) :
    ∀ (b t : ℕ), (flip bind (N M c q eIn eOut).step)^[b + 1]
      (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
              stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) [] (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a [] [] vr vl (List.replicate n true) [] (List.replicate (b + t) true) [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro t; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ b ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate (b + 1) true) (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate (t + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopy (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (j : Fin q.natDegree) (a vr vl : List Bool) (t : ℕ) :
    ∀ (n b nt : ℕ), (flip bind (N M c q eIn eOut).step)^[n + 1]
      (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
              stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
             stk := mk M [] a [] [] vr vl [] (List.replicate (n + b) true) (List.replicate t true) (List.replicate (n + nt) true) (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    intro b nt; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ n ih =>
    intro b nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate (n + 1) true) (List.replicate b true) (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate (b + 1) true) (List.replicate t true) (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulRest (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (j : Fin q.natDegree) (a vr vl : List Bool) (b t : ℕ) :
    ∀ (nt n : ℕ), (flip bind (N M c q eIn eOut).step)^[nt + 1]
      (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
              stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a [] [] vr vl (List.replicate (nt + n) true) (List.replicate b true) (List.replicate t true) [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro n; rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ nt ih =>
    intro n; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) (List.replicate (nt + 1) true) (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate (n + 1) true) (List.replicate b true) (List.replicate t true) (List.replicate nt true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (n + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuter (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (j : Fin q.natDegree) (a vr vl : List Bool) (n : ℕ) :
    ∀ (t b : ℕ), (flip bind (N M c q eIn eOut).step)^[t * (2 * n + 3) + 1]
      (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
              stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) [] (fun _ => []) }) =
      some { l := some (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)), var := (M.initialState, none),
             stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate (t * n + b) true) [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro b; rw [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ t ih =>
    intro b
    have hsplit : (t + 1) * (2 * n + 3) + 1 = (t * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate (t + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate n true) (List.replicate b true) (List.replicate t true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have h2 := run_hMulCopy M c q eIn eOut j a vr vl t n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRest M c q eIn eOut j a vr vl (n + b) t n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    have hring : t * n + (n + b) = (t + 1) * n + b := by ring
    rw [hring]

private lemma run_horner_from (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr vl : List Bool) (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ q.natDegree),
      ∃ steps ≤ (r + 1) * (q.eval (n + 1) * (2 * n + 4) + 3),
        (flip bind (N M c q eIn eOut).step)^[steps]
          (some { l := some (.inr (.hAdd ⟨q.natDegree - r, by omega⟩)), var := (M.initialState, none),
                  stk := mk M [] a [] [] vr vl (List.replicate n true)
                    (List.replicate (horner q n (q.natDegree - r) * n) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .drainN), var := (M.initialState, none),
                 stk := mk M [] a [] [] vr vl (List.replicate n true)
                   (List.replicate (q.eval n) true) [] [] (fun _ => []) } := by
  intro r; induction r with
  | zero =>
    intro _; refine ⟨1, by omega, ?_⟩
    have hcoeff : q.coeff 0 + horner q n q.natDegree * n = q.eval n := by
      rw [← horner_eval q n, horner, Nat.sub_self, Nat.add_comm]
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, Nat.sub_zero]
    erw [stepAux_pushMany_b]
    simp only [Nat.sub_self, lt_self_iff_false, ↓reduceDIte, TM2.stepAux]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    rw [← List.replicate_add, hcoeff]
  | succ r ih =>
    intro hr
    set k := q.natDegree - (r + 1)
    have hklt : k < q.natDegree := by omega
    have hk1 : k + 1 = q.natDegree - r := by omega
    set v := horner q n (k + 1)
    have hv_eq : q.coeff (q.natDegree - k) + horner q n k * n = v := by
      change q.coeff (q.natDegree - k) + horner q n k * n = horner q n k * n + q.coeff (q.natDegree - k)
      omega
    have hv_le : v ≤ q.eval (n + 1) := horner_le_eval_succ q n (k + 1) (by omega)
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr (.hAdd ⟨k, by omega⟩)), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate n true)
                  (List.replicate (horner q n k * n) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove ⟨k, hklt⟩)), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate n true)
                 (List.replicate v true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_b]
      simp only [hklt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
      all_goals simp only [mk]
      rw [← List.replicate_add, hv_eq]
    have h2 := run_hMulMove M c q eIn eOut ⟨k, hklt⟩ a vr vl n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter M c q eIn eOut ⟨k, hklt⟩ a vr vl n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (by omega)
    refine ⟨sRest + (v * (2 * n + 3) + 1) + (v + 1) + 1, ?_, ?_⟩
    · have hstep : (v * (2 * n + 3) + 1) + (v + 1) + 1 ≤ q.eval (n + 1) * (2 * n + 4) + 3 := by
        have hmul : v * (2 * n + 4) ≤ q.eval (n + 1) * (2 * n + 4) := Nat.mul_le_mul_right _ hv_le
        linarith
      have hrw : (r + 1 + 1) * (q.eval (n + 1) * (2 * n + 4) + 3) =
          (r + 1) * (q.eval (n + 1) * (2 * n + 4) + 3) + (q.eval (n + 1) * (2 * n + 4) + 3) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
          Function.iterate_add_apply, h2, Function.iterate_add_apply]
      have hnext : (⟨k + 1, Nat.succ_lt_succ hklt⟩ : Fin (q.natDegree + 1)) =
          ⟨q.natDegree - r, by omega⟩ := Fin.ext hk1
      rw [hnext] at h3; rw [h3]
      have hv_k : v * n = horner q n (q.natDegree - r) * n := by simp [v, hk1]
      rw [hv_k]; exact hrunRest

private lemma run_drainN (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr vl b : List Bool) (n : ℕ) :
    (flip bind (N M c q eIn eOut).step)^[n + 1]
      (some { l := some (.inr .drainN), var := (M.initialState, none),
              stk := mk M [] a [] [] vr vl (List.replicate n true) b [] [] (fun _ => []) }) =
      some { l := some (.inr .cmpV), var := (M.initialState, none),
             stk := mk M [] a [] [] vr vl [] b [] [] (fun _ => []) } := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ n ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .drainN), var := (M.initialState, none),
                stk := mk M [] a [] [] vr vl (List.replicate (n + 1) true) b [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none),
               stk := mk M [] a [] [] vr vl (List.replicate n true) b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_cmpV_le (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr : List Bool) :
    ∀ (vl b : ℕ), vl ≤ b →
      (flip bind (N M c q eIn eOut).step)^[vl + 1]
        (some { l := some (.inr .cmpV), var := (M.initialState, none),
                stk := mk M [] a [] [] vr (List.replicate vl true) [] (List.replicate b true) [] [] (fun _ => []) }) =
        some { l := some (.inr .drainB), var := (M.initialState, none),
               stk := mk M [] a [] [] vr [] [] (List.replicate (b - vl) true) [] [] (fun _ => []) } := by
  intro vl; induction vl with
  | zero =>
    intro b _; rw [Nat.zero_add, Nat.sub_zero, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ vl ih =>
    intro b hle; cases b with
    | zero => omega
    | succ b =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .cmpV), var := (M.initialState, none),
                  stk := mk M [] a [] [] vr (List.replicate (vl + 1) true) [] (List.replicate (b + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpV), var := (M.initialState, none),
                 stk := mk M [] a [] [] vr (List.replicate vl true) [] (List.replicate b true) [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih b (by omega)

private lemma run_cmpV_gt (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr : List Bool) :
    ∀ (b vl : ℕ), b < vl →
      (flip bind (N M c q eIn eOut).step)^[b + 1]
        (some { l := some (.inr .cmpV), var := (M.initialState, none),
                stk := mk M [] a [] [] vr (List.replicate vl true) [] (List.replicate b true) [] [] (fun _ => []) }) =
        some { l := some (.inr .dInp), var := (M.initialState, none),
               stk := mk M [] a [] [] vr (List.replicate (vl - b - 1) true) [] [] [] [] (fun _ => []) } := by
  intro b; induction b with
  | zero =>
    intro vl hlt; cases vl with
    | zero => omega
    | succ vl =>
      rw [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
        cond_true, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ b ih =>
    intro vl hlt; cases vl with
    | zero => omega
    | succ vl =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .cmpV), var := (M.initialState, none),
                  stk := mk M [] a [] [] vr (List.replicate (vl + 1) true) [] (List.replicate (b + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpV), var := (M.initialState, none),
                 stk := mk M [] a [] [] vr (List.replicate vl true) [] (List.replicate b true) [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih vl (by omega)

private lemma run_drainB (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vr : List Bool) (b : ℕ) :
    (flip bind (N M c q eIn eOut).step)^[b + 1]
      (some { l := some (.inr .drainB), var := (M.initialState, none),
              stk := mk M [] a [] [] vr [] [] (List.replicate b true) [] [] (fun _ => []) }) =
      some { l := some (.inr .revV1), var := (M.initialState, none),
             stk := mk M [] a [] [] vr [] [] [] [] [] (fun _ => []) } := by
  induction b with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ b ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .drainB), var := (M.initialState, none),
                stk := mk M [] a [] [] vr [] [] (List.replicate (b + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .drainB), var := (M.initialState, none),
               stk := mk M [] a [] [] vr [] [] (List.replicate b true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_revV1 (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a : List Bool) :
    ∀ (vr t : List Bool), (flip bind (N M c q eIn eOut).step)^[vr.length + 1]
      (some { l := some (.inr .revV1), var := (M.initialState, none),
              stk := mk M [] a [] [] vr [] [] [] t [] (fun _ => []) }) =
      some { l := some (.inr .revV2), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] [] [] (vr.reverse ++ t) [] (fun _ => []) } := by
  intro vr; induction vr with
  | nil =>
    intro t; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro t; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .revV1), var := (M.initialState, none),
                stk := mk M [] a [] [] (b :: bs) [] [] [] t [] (fun _ => []) }) =
        some { l := some (.inr .revV1), var := (M.initialState, none),
               stk := mk M [] a [] [] bs [] [] [] (b :: t) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: t)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_revV2 (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (t a : List Bool), (flip bind (N M c q eIn eOut).step)^[t.length + 1]
      (some { l := some (.inr .revV2), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] [] [] t [] (fun _ => []) }) =
      some { l := some (.inr .mvM), var := (M.initialState, none),
             stk := mk M [] (t.reverse ++ a) [] [] [] [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | nil =>
    intro a; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro a; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .revV2), var := (M.initialState, none),
                stk := mk M [] a [] [] [] [] [] [] (b :: bs) [] (fun _ => []) }) =
        some { l := some (.inr .revV2), var := (M.initialState, none),
               stk := mk M [] (b :: a) [] [] [] [] [] [] bs [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: a)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_mvM (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (a : List Bool) (bs : List (M.Γ M.k₀)),
      (flip bind (N M c q eIn eOut).step)^[a.length + 1]
        (some { l := some (.inr .mvM), var := (M.initialState, none),
                stk := mk M [] a [] [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ bs) }) =
        some (lC M c q eIn eOut (initList M (a.reverse.map eIn.symm ++ bs))) := by
  intro a; induction a with
  | nil =>
    intro bs; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false, lC, initList, Option.map]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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
    have h1 : flip bind (N M c q eIn eOut).step
        (some { l := some (.inr .mvM), var := (M.initialState, none),
                stk := mk M [] (b :: as) [] [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ bs) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none),
               stk := mk M [] as [] [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ (eIn.symm b :: bs)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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

private lemma run_drain (M : FinTM2) (c : ℕ) (q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i a e pl vr vl n b t nt : List Bool) :
    ∃ steps ≤ i.length + a.length + e.length + pl.length + vr.length + vl.length +
        n.length + b.length + t.length + nt.length + 10,
      (flip bind (N M c q eIn eOut).step)^[steps]
        (some { l := some (.inr .dInp), var := (M.initialState, none),
                stk := mk M i a e pl vr vl n b t nt (fun _ => []) }) =
        some (haltList (N M c q eIn eOut) [eOut.symm false]) := by
  have h1 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dInp), var := (M.initialState, none), stk := mk M l a e pl vr vl n b t nt (fun _ => []) }) =
      some { l := some (.inr .dAcc), var := (M.initialState, none), stk := mk M [] a e pl vr vl n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dInp), var := (M.initialState, none), stk := mk M (x :: xs) a e pl vr vl n b t nt (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none), stk := mk M xs a e pl vr vl n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dAcc), var := (M.initialState, none), stk := mk M [] l e pl vr vl n b t nt (fun _ => []) }) =
      some { l := some (.inr .dE), var := (M.initialState, none), stk := mk M [] [] e pl vr vl n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dAcc), var := (M.initialState, none), stk := mk M [] (x :: xs) e pl vr vl n b t nt (fun _ => []) }) =
          some { l := some (.inr .dAcc), var := (M.initialState, none), stk := mk M [] xs e pl vr vl n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dE), var := (M.initialState, none), stk := mk M [] [] l pl vr vl n b t nt (fun _ => []) }) =
      some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] [] [] pl vr vl n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dE), var := (M.initialState, none), stk := mk M [] [] (x :: xs) pl vr vl n b t nt (fun _ => []) }) =
          some { l := some (.inr .dE), var := (M.initialState, none), stk := mk M [] [] xs pl vr vl n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] [] [] l vr vl n b t nt (fun _ => []) }) =
      some { l := some (.inr .dVR), var := (M.initialState, none), stk := mk M [] [] [] [] vr vl n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] [] [] (x :: xs) vr vl n b t nt (fun _ => []) }) =
          some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] [] [] xs vr vl n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h5 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dVR), var := (M.initialState, none), stk := mk M [] [] [] [] l vl n b t nt (fun _ => []) }) =
      some { l := some (.inr .dVL), var := (M.initialState, none), stk := mk M [] [] [] [] [] vl n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dVR), var := (M.initialState, none), stk := mk M [] [] [] [] (x :: xs) vl n b t nt (fun _ => []) }) =
          some { l := some (.inr .dVR), var := (M.initialState, none), stk := mk M [] [] [] [] xs vl n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h6 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dVL), var := (M.initialState, none), stk := mk M [] [] [] [] [] l n b t nt (fun _ => []) }) =
      some { l := some (.inr .dN), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] n b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dVL), var := (M.initialState, none), stk := mk M [] [] [] [] [] (x :: xs) n b t nt (fun _ => []) }) =
          some { l := some (.inr .dVL), var := (M.initialState, none), stk := mk M [] [] [] [] [] xs n b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h7 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dN), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] l b t nt (fun _ => []) }) =
      some { l := some (.inr .dB), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] b t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dN), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] (x :: xs) b t nt (fun _ => []) }) =
          some { l := some (.inr .dN), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] xs b t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h8 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dB), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] l t nt (fun _ => []) }) =
      some { l := some (.inr .dT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] t nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dB), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] (x :: xs) t nt (fun _ => []) }) =
          some { l := some (.inr .dB), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] xs t nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h9 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] l nt (fun _ => []) }) =
      some { l := some (.inr .dNT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] nt (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] (x :: xs) nt (fun _ => []) }) =
          some { l := some (.inr .dT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] xs nt (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h10 : ∀ l : List Bool, (flip bind (N M c q eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dNT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] l (fun _ => []) }) =
      some (haltList (N M c q eIn eOut) [eOut.symm false]) := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false, haltList]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c q eIn eOut).step
          (some { l := some (.inr .dNT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] (x :: xs) (fun _ => []) }) =
          some { l := some (.inr .dNT), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] xs (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  refine ⟨(nt.length + 1) + (t.length + 1) + (b.length + 1) + (n.length + 1) +
      (vl.length + 1) + (vr.length + 1) + (pl.length + 1) + (e.length + 1) +
      (a.length + 1) + (i.length + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, h1 i, Function.iterate_add_apply, h2 a,
      Function.iterate_add_apply, h3 e, Function.iterate_add_apply, h4 pl,
      Function.iterate_add_apply, h5 vr, Function.iterate_add_apply, h6 vl,
      Function.iterate_add_apply, h7 n, Function.iterate_add_apply, h8 b,
      Function.iterate_add_apply, h9 t, h10 nt]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1.H3 := by
  intro c q S ⟨M⟩
  let M' := N M.tm c q M.inputAlphabet M.outputAlphabet
  let Q1 : Polynomial ℕ := q.comp (Polynomial.X + 2)
  let T1 : Polynomial ℕ := M.time.comp (12 * Polynomial.X + 10)
  let Ptot : Polynomial ℕ :=
    T1 + (Polynomial.C (q.natDegree + 1)) * (Q1 * (2 * Polynomial.X + 6) + 3) +
    2 * Q1 + Polynomial.C (4 * c + 50) * Polynomial.X + Polynomial.C (4 * c + 50)
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := Ptot
    outputsFun := fun xu => ?_
  }⟩
  rcases xu with ⟨x, u⟩
  suffices hEx : ∃ s ≤ Ptot.eval (bitEncode (x, u)).length,
      (flip bind M'.step)^[s] (some (initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (x, u))))) =
        some (haltList M' (List.map M.outputAlphabet.invFun [
          match undelimit u with
          | none => false
          | some vs =>
            decide (vs.2 = List.replicate (2 ^ (c * x.length + c)) true) &&
              decide (vs.1.length ≤ q.eval (delimit x ++ vs.2).length) &&
              S (delimit x ++ vs.2, vs.1)])) by
    exact Classical.choice (let ⟨s, hle, hs⟩ := hEx; ⟨⟨⟨s, hs⟩, hle⟩⟩)
  set L := (bitEncode (x, u)).length
  have hL_eq : L = 6 * x.length + 3 * u.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode u).length = _
    rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]; omega
  have hx_le : x.length ≤ L := by omega
  have hu_le : u.length ≤ L := by omega
  have hcx_le : c * x.length ≤ c * L := Nat.mul_le_mul_left c hx_le
  have hPtot : Ptot.eval L =
      M.time.eval (12 * L + 10) +
      (q.natDegree + 1) * (q.eval (L + 2) * (2 * L + 6) + 3) +
      2 * q.eval (L + 2) + 4 * (c * L) + 50 * L + 4 * c + 50 := by
    simp only [Ptot, T1, Q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_ofNat]
    ring
  have hinit : initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (x, u))) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (bitEncode (x, u)) [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Equiv.invFun_as_coe, List.map_id, initList, M', N]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  rw [hinit]
  have hbe : bitEncode (x, u) = delimit (bitEncode x) ++ bitEncode u := rfl
  rw [hbe]
  have hpx := run_px M.tm c q M.inputAlphabet M.outputAlphabet x (bitEncode u) [] 0 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hpx
  have haccx_len : (dPref (bitEncode (delimit x))).reverse.length = 12 * x.length + 6 := by
    rw [List.length_reverse, len_dPref, len_bitEncode_list, len_delimit]; omega
  rcases undelimit_cases u with ⟨v, pad, rfl, h_und⟩ | ⟨h_und, v, hu_eq⟩
  · rw [h_und]
    have hv_le : v.length ≤ L := by
      have : (delimit v ++ pad).length = 2 * v.length + 1 + pad.length := by
        rw [List.length_append, len_delimit]
      omega
    have hpad_le : pad.length ≤ L := by
      have : (delimit v ++ pad).length = 2 * v.length + 1 + pad.length := by
        rw [List.length_append, len_delimit]
      omega
    have hpv := run_pv_ok M.tm c q M.inputAlphabet M.outputAlphabet v pad
      (dPref (bitEncode (delimit x))).reverse (List.replicate (c * x.length + c) true)
      (List.replicate (2 * x.length + 1) true)
    by_cases hall : pad = List.replicate pad.length true
    · have hpp := run_ppad_allTrue M.tm c q M.inputAlphabet M.outputAlphabet
        (List.replicate (c * x.length + c) true) (bitEncode v).reverse (List.replicate v.length true)
        pad.length 0 (2 * x.length + 1) (dPref (bitEncode (delimit x))).reverse
      simp only [List.replicate_zero, Nat.add_zero] at hpp
      conv at hpp => lhs; rw [← hall]
      have hacc_eq : false :: (dPref (bitEncode (List.replicate pad.length true))).reverse ++
          (dPref (bitEncode (delimit x))).reverse =
          (delimit (bitEncode (delimit x ++ pad))).reverse := by
        rw [← hall, bitEncode_append, delimit_append]
        have hd : delimit (bitEncode pad) = dPref (bitEncode pad) ++ [false] := by
          rw [← List.append_nil (bitEncode pad), delimit_append]; simp [delimit]
        rw [hd, List.reverse_append, List.reverse_append]; simp
      rw [hacc_eq] at hpp
      have hn_eq : pad.length + (2 * x.length + 1) = (delimit x ++ pad).length := by
        rw [List.length_append, len_delimit]; omega
      rw [hn_eq] at hpp
      have hn_le : (delimit x ++ pad).length ≤ L + 1 := by
        rw [List.length_append, len_delimit]
        have : (delimit v ++ pad).length = 2 * v.length + 1 + pad.length := by
          rw [List.length_append, len_delimit]
        omega
      have hacc_len : (delimit (bitEncode (delimit x ++ pad))).reverse.length =
          12 * x.length + 6 * pad.length + 7 := by
        rw [List.length_reverse, len_delimit, len_bitEncode_list, List.length_append, len_delimit]; omega
      by_cases hpow : pad.length = 2 ^ (c * x.length + c)
      · obtain ⟨sPow, hsPow, hrunPow⟩ :=
          (run_powLoop M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
            (List.replicate v.length true) (List.replicate (delimit x ++ pad).length true)
            (c * x.length + c) pad.length).1 hpow
        obtain ⟨sH, hsH, hrunH⟩ := run_horner_from M.tm c q M.inputAlphabet M.outputAlphabet
          (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
          (List.replicate v.length true) (delimit x ++ pad).length q.natDegree le_rfl
        simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at hrunH
        have hdn := run_drainN M.tm c q M.inputAlphabet M.outputAlphabet
          (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
          (List.replicate v.length true) (List.replicate (q.eval (delimit x ++ pad).length) true)
          (delimit x ++ pad).length
        have hq_le : q.eval ((delimit x ++ pad).length + 1) ≤ q.eval (L + 2) :=
          eval_mono_nat q (by omega)
        have hq0_le : q.eval (delimit x ++ pad).length ≤ q.eval (L + 2) :=
          eval_mono_nat q (by omega)
        have hsH_le : sH ≤ (q.natDegree + 1) * (q.eval (L + 2) * (2 * L + 6) + 3) := by
          refine le_trans hsH (Nat.mul_le_mul_left _ ?_)
          have hmul : q.eval ((delimit x ++ pad).length + 1) * (2 * (delimit x ++ pad).length + 4) ≤
              q.eval (L + 2) * (2 * L + 6) := Nat.mul_le_mul hq_le (by omega)
          omega
        by_cases hvl : v.length ≤ q.eval (delimit x ++ pad).length
        · have hcmp := run_cmpV_le M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
            v.length (q.eval (delimit x ++ pad).length) hvl
          have hdb := run_drainB M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
            (q.eval (delimit x ++ pad).length - v.length)
          have hrv1 := run_revV1 M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrv1
          have hrv2 := run_revV2 M.tm c q M.inputAlphabet M.outputAlphabet
            (bitEncode v) (delimit (bitEncode (delimit x ++ pad))).reverse
          have harg_enc : (bitEncode v).reverse ++ (delimit (bitEncode (delimit x ++ pad))).reverse =
              (bitEncode (delimit x ++ pad, v)).reverse := by
            change _ = (delimit (bitEncode (delimit x ++ pad)) ++ bitEncode v).reverse
            rw [List.reverse_append]
          rw [harg_enc] at hrv2
          have hmv := run_mvM M.tm c q M.inputAlphabet M.outputAlphabet
            (bitEncode (delimit x ++ pad, v)).reverse []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
          have hupd0 : update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] = fun _ => [] := by
            funext k; by_cases hk : k = M.tm.k₀
            · subst hk; simp [update]
            · simp [update, hk]
          rw [hupd0] at hmv
          obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun (delimit x ++ pad, v)
          change sM ≤ M.time.eval (bitEncode (delimit x ++ pad, v)).length at hsM
          have hrunMN := iter_lC M.tm c q M.inputAlphabet M.outputAlphabet sM _ _ hrunM
          have harg_len : (bitEncode (delimit x ++ pad, v)).length ≤ 12 * L + 10 := by
            change (delimit (bitEncode (delimit x ++ pad)) ++ bitEncode v).length ≤ _
            rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list,
              List.length_append, len_delimit]
            have : (delimit v ++ pad).length = 2 * v.length + 1 + pad.length := by
              rw [List.length_append, len_delimit]
            omega
          have hT_le : M.time.eval (bitEncode (delimit x ++ pad, v)).length ≤ M.time.eval (12 * L + 10) :=
            eval_mono_nat M.time harg_len
          refine ⟨sM + ((bitEncode (delimit x ++ pad, v)).length + 1) + ((bitEncode v).length + 1) +
              ((bitEncode v).length + 1) + (q.eval (delimit x ++ pad).length - v.length + 1) +
              (v.length + 1) + ((delimit x ++ pad).length + 1) + sH + sPow +
              (pad.length + 1) + (v.length + 1) + (x.length + 1), ?_, ?_⟩
          · rw [hPtot, len_bitEncode_list]
            have hsum_q : (q.eval (delimit x ++ pad).length - v.length + 1) + (v.length + 1) =
                q.eval (delimit x ++ pad).length + 2 := by omega
            have harg2 : (bitEncode (delimit x ++ pad, v)).length =
                12 * x.length + 6 * pad.length + 3 * v.length + 7 := by
              change (delimit (bitEncode (delimit x ++ pad)) ++ bitEncode v).length = _
              rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list,
                List.length_append, len_delimit]; omega
            omega
          · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpv,
                Function.iterate_add_apply, hpp, Function.iterate_add_apply, hrunPow,
                Function.iterate_add_apply, hrunH, Function.iterate_add_apply, hdn,
                Function.iterate_add_apply, hcmp, Function.iterate_add_apply, hdb,
                Function.iterate_add_apply, hrv1, Function.iterate_add_apply, hrv2,
                Function.iterate_add_apply, hmv]
            erw [hrunMN]
            dsimp only
            have hpad_eq : pad = List.replicate (2 ^ (c * x.length + c)) true := by
              rw [← hpow]; exact hall
            rw [decide_eq_true hpad_eq, decide_eq_true hvl, Bool.true_and, Bool.true_and]
            dsimp only [lC, haltList, M', N]
            apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
            rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · simp [mk]
            · by_cases hs : s = M.tm.k₁
              · subst hs; simp [mk]; rfl
              · simp [mk, hs]
        · have hcmp := run_cmpV_gt M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
            (q.eval (delimit x ++ pad).length) v.length (by omega)
          obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c q M.inputAlphabet M.outputAlphabet []
            (delimit (bitEncode (delimit x ++ pad))).reverse [] [] (bitEncode v).reverse
            (List.replicate (v.length - q.eval (delimit x ++ pad).length - 1) true) [] [] [] []
          refine ⟨sD + (q.eval (delimit x ++ pad).length + 1) + ((delimit x ++ pad).length + 1) +
              sH + sPow + (pad.length + 1) + (v.length + 1) + (x.length + 1), ?_, ?_⟩
          · rw [hPtot]
            simp only [List.length_nil, List.length_replicate, List.length_reverse,
              len_bitEncode_list, hacc_len] at hsD
            omega
          · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpv,
                Function.iterate_add_apply, hpp, Function.iterate_add_apply, hrunPow,
                Function.iterate_add_apply, hrunH, Function.iterate_add_apply, hdn,
                Function.iterate_add_apply, hcmp, hrunD]
            dsimp only
            rw [decide_eq_false hvl, Bool.and_false, Bool.false_and]
            rfl
      · obtain ⟨sPow, e', pl', t', hsPow, he', hpl', ht', hrunPow⟩ :=
          (run_powLoop M.tm c q M.inputAlphabet M.outputAlphabet
            (delimit (bitEncode (delimit x ++ pad))).reverse (bitEncode v).reverse
            (List.replicate v.length true) (List.replicate (delimit x ++ pad).length true)
            (c * x.length + c) pad.length).2 hpow
        obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c q M.inputAlphabet M.outputAlphabet []
          (delimit (bitEncode (delimit x ++ pad))).reverse e' pl' (bitEncode v).reverse
          (List.replicate v.length true) (List.replicate (delimit x ++ pad).length true) [] t' []
        refine ⟨sD + sPow + (pad.length + 1) + (v.length + 1) + (x.length + 1), ?_, ?_⟩
        · rw [hPtot]
          simp only [List.length_nil, List.length_replicate, List.length_reverse,
            len_bitEncode_list, hacc_len] at hsD
          omega
        · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpv,
              Function.iterate_add_apply, hpp, Function.iterate_add_apply, hrunPow, hrunD]
          dsimp only
          have hpad_ne : pad ≠ List.replicate (2 ^ (c * x.length + c)) true := by
            intro heq; apply hpow; have := congrArg List.length heq; simpa using this
          rw [decide_eq_false hpad_ne, Bool.false_and, Bool.false_and]
          rfl
    · obtain ⟨sPad, i', a', pl', n', hsPad, hi', ha', hpl', hn', hrunPad⟩ :=
        run_ppad_hasFalse M.tm c q M.inputAlphabet M.outputAlphabet pad
          (dPref (bitEncode (delimit x))).reverse (List.replicate (c * x.length + c) true)
          (bitEncode v).reverse (List.replicate v.length true) (2 * x.length + 1) hall
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c q M.inputAlphabet M.outputAlphabet i' a'
        (List.replicate (c * x.length + c) true) pl' (bitEncode v).reverse
        (List.replicate v.length true) n' [] [] []
      refine ⟨sD + sPad + (v.length + 1) + (x.length + 1), ?_, ?_⟩
      · rw [hPtot]
        simp only [List.length_nil, List.length_replicate, List.length_reverse,
          len_bitEncode_list, haccx_len] at hsD ha'
        omega
      · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpv,
            Function.iterate_add_apply, hrunPad, hrunD]
        dsimp only
        have hpad_ne : pad ≠ List.replicate (2 ^ (c * x.length + c)) true := by
          intro heq; apply hall; rw [heq]; simp
        rw [decide_eq_false hpad_ne, Bool.false_and, Bool.false_and]
        rfl
  · rw [h_und]
    have hv_le : v.length ≤ L := by
      rcases hu_eq with rfl | rfl
      · rw [len_dPref] at hL_eq; omega
      · rw [List.length_append, len_dPref] at hL_eq; omega
    have hpv := run_pv_none M.tm c q M.inputAlphabet M.outputAlphabet u v
      (dPref (bitEncode (delimit x))).reverse (List.replicate (c * x.length + c) true)
      (List.replicate (2 * x.length + 1) true) hu_eq
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c q M.inputAlphabet M.outputAlphabet []
      (dPref (bitEncode (delimit x))).reverse (List.replicate (c * x.length + c) true) []
      (bitEncode v).reverse (List.replicate v.length true) (List.replicate (2 * x.length + 1) true) [] [] []
    refine ⟨sD + (v.length + 1) + (x.length + 1), ?_, ?_⟩
    · rw [hPtot]
      simp only [List.length_nil, List.length_replicate, List.length_reverse,
        len_bitEncode_list, haccx_len] at hsD
      omega
    · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpv, hrunD]
      rfl

end OMA.NPnecoNPR2H2R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1.H3 :=
  OMA.NPnecoNPR2H2R1H3.solution

