import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R13

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.NP_ne_coNP.R12.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step ComplexityTheory.NP_ne_coNP.R12.H2,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

-- Step ComplexityTheory.NP_ne_coNP.R12.H2: delimited two-witness verifier with polynomial length bounds is in P

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPneCoNPR12H2

private inductive Aux | inp | acc | xLen | wLen | xwLen | vLen | bud | tmp | nTmp
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .xLen, .wLen, .xwLen, .vLen, .bud, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p q : Polynomial ℕ)
  | px | pw | pv
  | pAdd (j : Fin (p.natDegree + 1))
  | pMulMove (j : Fin p.natDegree)
  | pMulOuter (j : Fin p.natDegree)
  | pMulCopy (j : Fin p.natDegree)
  | pMulRest (j : Fin p.natDegree)
  | drainX | cmpW | okDrainBud1
  | qAdd (j : Fin (q.natDegree + 1))
  | qMulMove (j : Fin q.natDegree)
  | qMulOuter (j : Fin q.natDegree)
  | qMulCopy (j : Fin q.natDegree)
  | qMulRest (j : Fin q.natDegree)
  | drainXW | cmpV | okDrainBud2 | mv
  | fInp | fX | fW | fXW | fV | fBud | fAcc
  deriving DecidableEq

private def phEquiv (p q : Polynomial ℕ) :
    Ph p q ≃ Fin 17 ⊕ Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree) ⊕
      Fin (q.natDegree + 1) ⊕ (Fin 4 × Fin q.natDegree) where
  toFun
    | .px => .inl 0
    | .pw => .inl 1
    | .pv => .inl 2
    | .drainX => .inl 3
    | .cmpW => .inl 4
    | .okDrainBud1 => .inl 5
    | .drainXW => .inl 6
    | .cmpV => .inl 7
    | .okDrainBud2 => .inl 8
    | .mv => .inl 9
    | .fInp => .inl 10
    | .fX => .inl 11
    | .fW => .inl 12
    | .fXW => .inl 13
    | .fV => .inl 14
    | .fBud => .inl 15
    | .fAcc => .inl 16
    | .pAdd j => .inr (.inl j)
    | .pMulMove j => .inr (.inr (.inl (0, j)))
    | .pMulOuter j => .inr (.inr (.inl (1, j)))
    | .pMulCopy j => .inr (.inr (.inl (2, j)))
    | .pMulRest j => .inr (.inr (.inl (3, j)))
    | .qAdd j => .inr (.inr (.inr (.inl j)))
    | .qMulMove j => .inr (.inr (.inr (.inr (0, j))))
    | .qMulOuter j => .inr (.inr (.inr (.inr (1, j))))
    | .qMulCopy j => .inr (.inr (.inr (.inr (2, j))))
    | .qMulRest j => .inr (.inr (.inr (.inr (3, j))))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .pw
    | .inl ⟨2, _⟩ => .pv
    | .inl ⟨3, _⟩ => .drainX
    | .inl ⟨4, _⟩ => .cmpW
    | .inl ⟨5, _⟩ => .okDrainBud1
    | .inl ⟨6, _⟩ => .drainXW
    | .inl ⟨7, _⟩ => .cmpV
    | .inl ⟨8, _⟩ => .okDrainBud2
    | .inl ⟨9, _⟩ => .mv
    | .inl ⟨10, _⟩ => .fInp
    | .inl ⟨11, _⟩ => .fX
    | .inl ⟨12, _⟩ => .fW
    | .inl ⟨13, _⟩ => .fXW
    | .inl ⟨14, _⟩ => .fV
    | .inl ⟨15, _⟩ => .fBud
    | .inl ⟨16, _⟩ => .fAcc
    | .inl ⟨n + 17, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .pAdd j
    | .inr (.inr (.inl (⟨0, _⟩, j))) => .pMulMove j
    | .inr (.inr (.inl (⟨1, _⟩, j))) => .pMulOuter j
    | .inr (.inr (.inl (⟨2, _⟩, j))) => .pMulCopy j
    | .inr (.inr (.inl (⟨3, _⟩, j))) => .pMulRest j
    | .inr (.inr (.inl (⟨n + 4, h⟩, _))) => absurd h (by omega)
    | .inr (.inr (.inr (.inl j))) => .qAdd j
    | .inr (.inr (.inr (.inr (⟨0, _⟩, j)))) => .qMulMove j
    | .inr (.inr (.inr (.inr (⟨1, _⟩, j)))) => .qMulOuter j
    | .inr (.inr (.inr (.inr (⟨2, _⟩, j)))) => .qMulCopy j
    | .inr (.inr (.inr (.inr (⟨3, _⟩, j)))) => .qMulRest j
    | .inr (.inr (.inr (.inr (⟨n + 4, h⟩, _)))) => absurd h (by omega)
  left_inv := by
    rintro (_ | _ | _ | j | j | j | j | j | _ | _ | _ | j | j | j | j | j |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩ | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (p q : Polynomial ℕ) : Fintype (Ph p q) :=
  Fintype.ofEquiv _ (phEquiv p q).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn k (fun _ => Bool) M.Γ

private def lS (M : FinTM2) (p q : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M p q s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M p q s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M p q s₁) (lS M p q s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def pushMany (M : FinTM2) (p q : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool)
  | 0, s => s
  | m + 1, s => .push (.inl k) (fun _ => true) (pushMany M p q k m s)

private def prg (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph p q → TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool)
  | .inl l => lS M p q (M.m l)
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
         .push (.inl .xLen) (fun _ => true) <|
         .push (.inl .xwLen) (fun _ => true) <|
         .push (.inl .xwLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .px)
        (.push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .xwLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pw)
  | .inr .pw =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.pop (.inl .inp) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2 == some true)
              (.pop (.inl .inp) (fun v o => (v.1, o)) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun v => v.2.getD false) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => false) <|
               .push (.inl .wLen) (fun _ => true) <|
               .push (.inl .xwLen) (fun _ => true) <|
               .load (fun v => (v.1, none)) <|
               .goto fun _ => .inr .pw)
              (.load (fun v => (v.1, none)) <|
               .goto fun _ => .inr .fInp))
           (.push (.inl .acc) (fun _ => false) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .pv))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .fInp)
  | .inr .pv =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .vLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pv)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.pAdd j) =>
    pushMany M p q .bud (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        .goto fun _ => .inr (.pMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainX
  | .inr (.pMulMove j) =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulMove j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulOuter j))
  | .inr (.pMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.pMulCopy j) =>
    .pop (.inl .xLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulRest j))
  | .inr (.pMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .xLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulRest j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.pMulOuter j))
  | .inr .drainX =>
    .pop (.inl .xLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainX)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cmpW)
  | .inr .cmpW =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .bud) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .cmpW)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .fInp))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud1)
  | .inr .okDrainBud1 =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud1)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.qAdd j) =>
    pushMany M p q .bud (q.coeff (q.natDegree - j.val)) <|
      if h : j.val < q.natDegree then
        .goto fun _ => .inr (.qMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainXW
  | .inr (.qMulMove j) =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulMove j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulOuter j))
  | .inr (.qMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.qMulCopy j) =>
    .pop (.inl .xwLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulRest j))
  | .inr (.qMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .xwLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulRest j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.qMulOuter j))
  | .inr .drainXW =>
    .pop (.inl .xwLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainXW)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cmpV)
  | .inr .cmpV =>
    .pop (.inl .vLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .bud) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .cmpV)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .fInp))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud2)
  | .inr .okDrainBud2 =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud2)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
  | .inr .mv =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inl M.main)
  | .inr .fInp =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fInp)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fX)
  | .inr .fX =>
    .pop (.inl .xLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fX)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fW)
  | .inr .fW =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fW)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fXW)
  | .inr .fXW =>
    .pop (.inl .xwLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fXW)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fV)
  | .inr .fV =>
    .pop (.inl .vLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fV)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fBud)
  | .inr .fBud =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fBud)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fAcc)
  | .inr .fAcc =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .fAcc)
        (.push (.inr M.k₁) (fun _ => eOut.symm false) <|
         .load (fun v => (v.1, none)) <| .halt)

private def N (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph p q
    main := .inr .px
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p q eIn eOut }

private def mk (M : FinTM2) (i a xl wl xwl vl b t nt : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .xLen => xl
  | .inl .wLen => wl
  | .inl .xwLen => xwl
  | .inl .vLen => vl
  | .inl .bud => b
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inr k => S k

@[simp] private lemma ur (M : FinTM2) (i a xl wl xwl vl b t nt : List Bool)
    (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (M.Γ k)) :
    update (mk M i a xl wl xwl vl b t nt S) (.inr k) v =
      mk M i a xl wl xwl vl b t nt (update S k v) := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lC (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c : M.Cfg) : (N M p q eIn eOut).Cfg :=
  { l := c.l.map Sum.inl, var := (c.var, none),
    stk := mk M [] [] [] [] [] [] [] [] [] c.stk }

private lemma stepAux_lS (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lS M p q s) (v, none) (mk M [] [] [] [] [] [] [] [] [] S) =
      lC M p q eIn eOut (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih v (update S k (f v :: S k))
  | peek k f s ih =>
    simp only [lS, TM2.stepAux, mk]
    exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih =>
    simp only [lS, TM2.stepAux]
    exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [lS, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [lS, TM2.stepAux, lC]; rfl
  | halt => simp [lS, TM2.stepAux, lC]; rfl

private lemma iter_lC (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (n : ℕ) (oc : Option M.Cfg) :
    (flip bind (N M p q eIn eOut).step)^[n] (Option.map (lC M p q eIn eOut) oc) =
      Option.map (lC M p q eIn eOut) ((flip bind M.step)^[n] oc) := by
  induction n generalizing oc with
  | zero => rfl
  | succ n ih =>
    cases oc with
    | none => exact ih none
    | some c =>
      change (flip bind (N M p q eIn eOut).step)^[n]
        ((N M p q eIn eOut).step (lC M p q eIn eOut c)) =
        Option.map (lC M p q eIn eOut) ((flip bind M.step)^[n] (M.step c))
      have hst : (N M p q eIn eOut).step (lC M p q eIn eOut c) =
          Option.map (lC M p q eIn eOut) (M.step c) := by
        rcases c with ⟨_ | l, var, stk⟩
        · rfl
        · simp only [FinTM2.step, TM2.step, lC, Option.map_some, N, prg]
          exact congrArg some (stepAux_lS M p q eIn eOut (M.m l) var stk)
      rw [hst]
      exact ih (M.step c)

private lemma stepAux_pushMany_bud (M : FinTM2) (p q : Polynomial ℕ)
    (m : ℕ) (s : TM2.Stmt (G M) (M.Λ ⊕ Ph p q) (M.σ × Option Bool))
    (v : M.σ × Option Bool) (a xl wl xwl vl b : List Bool) :
    TM2.stepAux (pushMany M p q .bud m s) v
        (mk M [] a xl wl xwl vl b [] [] (fun _ => [])) =
      TM2.stepAux s v
        (mk M [] a xl wl xwl vl (List.replicate m true ++ b) [] [] (fun _ => [])) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hupd : update (mk M [] a xl wl xwl vl b [] [] (fun _ => [])) (.inl .bud) (true :: b) =
        mk M [] a xl wl xwl vl (true :: b) [] [] (fun _ => []) := by
      funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hupd, ih (true :: b)]
    congr 1
    funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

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

private lemma run_px (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x rest acc xl xwl : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode x) ++ rest) acc xl [] xwl [] [] [] []
                (fun _ => []) }) =
      some { l := some (.inr .pw), var := (M.initialState, none),
             stk := mk M rest ((dPref (bitEncode (delimit x))).reverse ++ acc)
               (List.replicate x.length true ++ xl) []
               (List.replicate (delimit x).length true ++ xwl) [] [] [] [] (fun _ => []) } := by
  induction x generalizing acc xl xwl with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hbe1 : bitEncode ([false] : List Bool) = [true, false, false] := rfl
    simp only [delimit, hbe0, hbe1, List.length_singleton, List.length_nil, List.replicate_zero,
      List.nil_append, List.replicate_one, List.singleton_append]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, dPref, List.cons_append, List.head?, List.tail, beq_iff_eq, cond,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbeX : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have hbeD : bitEncode (true :: b :: delimit xs) =
        true :: true :: false :: true :: b :: false :: bitEncode (delimit xs) := rfl
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (b :: xs)) ++ rest) acc xl [] xwl [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode xs) ++ rest)
                 (false :: true :: b :: true :: true :: true ::
                  false :: true :: true :: true :: true :: true :: acc)
                 (true :: xl) [] (true :: true :: xwl) [] [] [] [] (fun _ => []) } := by
      rw [hbeX]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbeD, dPref, delimit, List.replicate_succ', List.append_assoc]

private lemma run_pw_some (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (w v acc xl wl xwl : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .pw), var := (M.initialState, none),
              stk := mk M (bitEncode (delimit w ++ v)) acc xl wl xwl [] [] [] []
                (fun _ => []) }) =
      some { l := some (.inr .pv), var := (M.initialState, none),
             stk := mk M (bitEncode v)
               (false :: (dPref (bitEncode w)).reverse ++ acc) xl
               (List.replicate w.length true ++ wl)
               (List.replicate w.length true ++ xwl) [] [] [] [] (fun _ => []) } := by
  induction w generalizing acc wl xwl with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hbe1 : bitEncode (false :: v) = true :: false :: false :: bitEncode v := rfl
    simp only [delimit, List.singleton_append, hbe1, hbe0, dPref, List.reverse_nil,
      List.nil_append, List.length_nil, List.replicate_zero]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b ws ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (true :: b :: (delimit ws ++ v)) =
        true :: true :: false :: true :: b :: false :: bitEncode (delimit ws ++ v) := rfl
    have hbeW : bitEncode (b :: ws) = true :: b :: false :: bitEncode ws := rfl
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .pw), var := (M.initialState, none),
                stk := mk M (bitEncode (delimit (b :: ws) ++ v)) acc xl wl xwl [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .pw), var := (M.initialState, none),
               stk := mk M (bitEncode (delimit ws ++ v))
                 (false :: true :: b :: true :: true :: true :: acc) xl
                 (true :: wl) (true :: xwl) [] [] [] [] (fun _ => []) } := by
      simp only [delimit, List.cons_append, hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbeW, dPref, List.replicate_succ', List.append_assoc]

private lemma run_pw_none (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (t acc xl wl xwl : List Bool) (hnone : undelimit t = none) :
    ∃ (steps : ℕ) (acc' wl' xwl' : List Bool),
      steps ≤ t.length + 1 ∧ acc'.length ≤ 6 * t.length + acc.length ∧
      wl'.length ≤ t.length + wl.length ∧ xwl'.length ≤ t.length + xwl.length ∧
      (flip bind (N M p q eIn eOut).step)^[steps]
        (some { l := some (.inr .pw), var := (M.initialState, none),
                stk := mk M (bitEncode t) acc xl wl xwl [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .fInp), var := (M.initialState, none),
               stk := mk M [] acc' xl wl' xwl' [] [] [] [] (fun _ => []) } := by
  generalize hlen : t.length = n
  induction n using Nat.strong_induction_on generalizing t acc wl xwl with
  | h n ih =>
    cases t with
    | nil =>
      refine ⟨1, acc, wl, xwl, by simp, by simp, by simp, by simp, ?_⟩
      have hbe0 : bitEncode ([] : List Bool) = [] := rfl
      rw [hbe0]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons c ts =>
      cases c with
      | false => simp [undelimit] at hnone
      | true =>
        cases ts with
        | nil =>
          refine ⟨1, acc, wl, xwl, by simp, by simp, by simp, by simp, ?_⟩
          have hbe1 : bitEncode [true] = [true, true, false] := rfl
          rw [hbe1]
          dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
            prg, TM2.stepAux, mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
          rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
        | cons b ts' =>
          have hnone' : undelimit ts' = none := by
            simp only [undelimit, Option.map_eq_none_iff] at hnone
            exact hnone
          have hbe : bitEncode (true :: b :: ts') =
              true :: true :: false :: true :: b :: false :: bitEncode ts' := rfl
          have h1 : flip bind (N M p q eIn eOut).step
              (some { l := some (.inr .pw), var := (M.initialState, none),
                      stk := mk M (bitEncode (true :: b :: ts')) acc xl wl xwl [] [] [] []
                        (fun _ => []) }) =
              some { l := some (.inr .pw), var := (M.initialState, none),
                     stk := mk M (bitEncode ts')
                       (false :: true :: b :: true :: true :: true :: acc) xl
                       (true :: wl) (true :: xwl) [] [] [] [] (fun _ => []) } := by
            rw [hbe]
            dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
              mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
            apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
            rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
          obtain ⟨st, acc', wl', xwl', hst, hacc, hwl, hxwl, hrun⟩ :=
            ih ts'.length (by simp at hlen; omega) ts'
              (false :: true :: b :: true :: true :: true :: acc)
              (true :: wl) (true :: xwl) hnone' rfl
          refine ⟨st + 1, acc', wl', xwl',
            by simp at hlen ⊢; omega, by simp at hlen hacc ⊢; omega,
            by simp at hlen hwl ⊢; omega, by simp at hlen hxwl ⊢; omega, ?_⟩
          rw [Function.iterate_succ_apply, h1]
          exact hrun

private lemma run_pv (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (v acc xl wl xwl vl : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[v.length + 1]
      (some { l := some (.inr .pv), var := (M.initialState, none),
              stk := mk M (bitEncode v) acc xl wl xwl vl [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.pAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none),
             stk := mk M [] ((bitEncode v).reverse ++ acc) xl wl xwl
               (List.replicate v.length true ++ vl) [] [] [] (fun _ => []) } := by
  induction v generalizing acc vl with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond, List.reverse_nil,
      List.nil_append, List.length_nil, List.replicate_zero]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b vs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: vs) = true :: b :: false :: bitEncode vs := rfl
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .pv), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: vs)) acc xl wl xwl vl [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pv), var := (M.initialState, none),
               stk := mk M (bitEncode vs) (false :: b :: true :: acc) xl wl xwl
                 (true :: vl) [] [] [] (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbe, List.replicate_succ', List.append_assoc]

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

private lemma run_pMulRest (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a wl xwl vl b t : List Bool) (k r : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.pMulRest j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate r true) wl xwl vl b t (List.replicate k true)
                (fun _ => []) }) =
      some { l := some (.inr (.pMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a (List.replicate (k + r) true) wl xwl vl b t [] (fun _ => []) } := by
  induction k generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.pMulRest j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate r true) wl xwl vl b t (List.replicate (k + 1) true)
                  (fun _ => []) }) =
        some { l := some (.inr (.pMulRest j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate (r + 1) true) wl xwl vl b t (List.replicate k true)
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_pMulCopy (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a wl xwl vl t : List Bool) (k b nt : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.pMulCopy j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate k true) wl xwl vl (List.replicate b true) t
                (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.pMulRest j)), var := (M.initialState, none),
             stk := mk M [] a [] wl xwl vl (List.replicate (k + b) true) t
               (List.replicate (k + nt) true) (fun _ => []) } := by
  induction k generalizing b nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.pMulCopy j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate (k + 1) true) wl xwl vl (List.replicate b true) t
                  (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.pMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate k true) wl xwl vl (List.replicate (b + 1) true) t
                 (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_pMulOuter (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a wl xwl vl : List Bool) (n m b : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.pMulOuter j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate n true) wl xwl vl (List.replicate b true)
                (List.replicate m true) [] (fun _ => []) }) =
      some { l := some (.inr (.pAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none),
             stk := mk M [] a (List.replicate n true) wl xwl vl (List.replicate (m * n + b) true)
               [] [] (fun _ => []) } := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.pMulOuter j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) wl xwl vl (List.replicate b true)
                  (List.replicate (m + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.pMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) wl xwl vl (List.replicate b true)
                 (List.replicate m true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have h2 := run_pMulCopy M p q eIn eOut j a wl xwl vl (List.replicate m true) n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_pMulRest M p q eIn eOut j a wl xwl vl (List.replicate (n + b) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_pMulMove (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a xl wl xwl vl : List Bool) (k t : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.pMulMove j)), var := (M.initialState, none),
              stk := mk M [] a xl wl xwl vl (List.replicate k true) (List.replicate t true) []
                (fun _ => []) }) =
      some { l := some (.inr (.pMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a xl wl xwl vl [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  induction k generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.pMulMove j)), var := (M.initialState, none),
                stk := mk M [] a xl wl xwl vl (List.replicate (k + 1) true) (List.replicate t true)
                  [] (fun _ => []) }) =
        some { l := some (.inr (.pMulMove j)), var := (M.initialState, none),
               stk := mk M [] a xl wl xwl vl (List.replicate k true) (List.replicate (t + 1) true)
                 [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hornerP (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a wl xwl vl : List Bool) (n rem : ℕ) (hrem : rem ≤ p.natDegree) :
    ∃ steps ≤ rem * (p.eval (n + 1) * (2 * n + 4) + 3) + 1,
      (flip bind (N M p q eIn eOut).step)^[steps]
        (some { l := some (.inr (.pAdd ⟨p.natDegree - rem, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) wl xwl vl
                  (List.replicate (horner p n (p.natDegree - rem) * n) true) [] []
                  (fun _ => []) }) =
        some { l := some (.inr .drainX), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) wl xwl vl
                 (List.replicate (p.eval n) true) [] [] (fun _ => []) } := by
  induction rem with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    have hcoeff : p.coeff 0 + horner p n p.natDegree * n = p.eval n := by
      rw [← horner_eval p n, horner, Nat.sub_self, Nat.add_comm]
    simp only [Nat.sub_zero]
    rw [Function.iterate_one]; dsimp only [flip, Bind.bind, Option.bind]
    simp only [FinTM2.step, TM2.step, N, prg]
    erw [stepAux_pushMany_bud]
    simp only [lt_irrefl, ↓reduceDIte, TM2.stepAux]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hcoeff]
  | succ r ih =>
    set idx := p.natDegree - (r + 1) with hidx
    have hlt : idx < p.natDegree := by omega
    have hnext : idx + 1 = p.natDegree - r := by omega
    have hadd_val : p.coeff (p.natDegree - idx) + horner p n idx * n = horner p n (idx + 1) := by
      rw [horner, Nat.add_comm]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.pAdd ⟨idx, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) wl xwl vl
                  (List.replicate (horner p n idx * n) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.pMulMove ⟨idx, hlt⟩)),
               var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) wl xwl vl
                 (List.replicate (horner p n (idx + 1)) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind]
      simp only [FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_bud]
      simp only [hlt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, hadd_val]
    have h2 := run_pMulMove M p q eIn eOut ⟨idx, hlt⟩ a (List.replicate n true) wl xwl vl
      (horner p n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_pMulOuter M p q eIn eOut ⟨idx, hlt⟩ a wl xwl vl n (horner p n (idx + 1)) 0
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

private lemma run_qMulRest (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a vl b t : List Bool) (k r : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.qMulRest j)), var := (M.initialState, none),
              stk := mk M [] a [] [] (List.replicate r true) vl b t (List.replicate k true)
                (fun _ => []) }) =
      some { l := some (.inr (.qMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a [] [] (List.replicate (k + r) true) vl b t [] (fun _ => []) } := by
  induction k generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.qMulRest j)), var := (M.initialState, none),
                stk := mk M [] a [] [] (List.replicate r true) vl b t (List.replicate (k + 1) true)
                  (fun _ => []) }) =
        some { l := some (.inr (.qMulRest j)), var := (M.initialState, none),
               stk := mk M [] a [] [] (List.replicate (r + 1) true) vl b t (List.replicate k true)
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_qMulCopy (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a vl t : List Bool) (k b nt : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.qMulCopy j)), var := (M.initialState, none),
              stk := mk M [] a [] [] (List.replicate k true) vl (List.replicate b true) t
                (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.qMulRest j)), var := (M.initialState, none),
             stk := mk M [] a [] [] [] vl (List.replicate (k + b) true) t
               (List.replicate (k + nt) true) (fun _ => []) } := by
  induction k generalizing b nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.qMulCopy j)), var := (M.initialState, none),
                stk := mk M [] a [] [] (List.replicate (k + 1) true) vl (List.replicate b true) t
                  (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.qMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a [] [] (List.replicate k true) vl (List.replicate (b + 1) true) t
                 (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_qMulOuter (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a vl : List Bool) (n m b : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.qMulOuter j)), var := (M.initialState, none),
              stk := mk M [] a [] [] (List.replicate n true) vl (List.replicate b true)
                (List.replicate m true) [] (fun _ => []) }) =
      some { l := some (.inr (.qAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none),
             stk := mk M [] a [] [] (List.replicate n true) vl (List.replicate (m * n + b) true)
               [] [] (fun _ => []) } := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.qMulOuter j)), var := (M.initialState, none),
                stk := mk M [] a [] [] (List.replicate n true) vl (List.replicate b true)
                  (List.replicate (m + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.qMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a [] [] (List.replicate n true) vl (List.replicate b true)
                 (List.replicate m true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have h2 := run_qMulCopy M p q eIn eOut j a vl (List.replicate m true) n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_qMulRest M p q eIn eOut j a vl (List.replicate (n + b) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_qMulMove (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a xwl vl : List Bool) (k t : ℕ) :
    (flip bind (N M p q eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.qMulMove j)), var := (M.initialState, none),
              stk := mk M [] a [] [] xwl vl (List.replicate k true) (List.replicate t true) []
                (fun _ => []) }) =
      some { l := some (.inr (.qMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a [] [] xwl vl [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  induction k generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.qMulMove j)), var := (M.initialState, none),
                stk := mk M [] a [] [] xwl vl (List.replicate (k + 1) true) (List.replicate t true)
                  [] (fun _ => []) }) =
        some { l := some (.inr (.qMulMove j)), var := (M.initialState, none),
               stk := mk M [] a [] [] xwl vl (List.replicate k true) (List.replicate (t + 1) true)
                 [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hornerQ (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a vl : List Bool) (n rem : ℕ) (hrem : rem ≤ q.natDegree) :
    ∃ steps ≤ rem * (q.eval (n + 1) * (2 * n + 4) + 3) + 1,
      (flip bind (N M p q eIn eOut).step)^[steps]
        (some { l := some (.inr (.qAdd ⟨q.natDegree - rem, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a [] [] (List.replicate n true) vl
                  (List.replicate (horner q n (q.natDegree - rem) * n) true) [] []
                  (fun _ => []) }) =
        some { l := some (.inr .drainXW), var := (M.initialState, none),
               stk := mk M [] a [] [] (List.replicate n true) vl
                 (List.replicate (q.eval n) true) [] [] (fun _ => []) } := by
  induction rem with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    have hcoeff : q.coeff 0 + horner q n q.natDegree * n = q.eval n := by
      rw [← horner_eval q n, horner, Nat.sub_self, Nat.add_comm]
    simp only [Nat.sub_zero]
    rw [Function.iterate_one]; dsimp only [flip, Bind.bind, Option.bind]
    simp only [FinTM2.step, TM2.step, N, prg]
    erw [stepAux_pushMany_bud]
    simp only [lt_irrefl, ↓reduceDIte, TM2.stepAux]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hcoeff]
  | succ r ih =>
    set idx := q.natDegree - (r + 1) with hidx
    have hlt : idx < q.natDegree := by omega
    have hnext : idx + 1 = q.natDegree - r := by omega
    have hadd_val : q.coeff (q.natDegree - idx) + horner q n idx * n = horner q n (idx + 1) := by
      rw [horner, Nat.add_comm]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr (.qAdd ⟨idx, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a [] [] (List.replicate n true) vl
                  (List.replicate (horner q n idx * n) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.qMulMove ⟨idx, hlt⟩)),
               var := (M.initialState, none),
               stk := mk M [] a [] [] (List.replicate n true) vl
                 (List.replicate (horner q n (idx + 1)) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind]
      simp only [FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_bud]
      simp only [hlt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, hadd_val]
    have h2 := run_qMulMove M p q eIn eOut ⟨idx, hlt⟩ a (List.replicate n true) vl
      (horner q n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_qMulOuter M p q eIn eOut ⟨idx, hlt⟩ a vl n (horner q n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨st, hst, hrest⟩ := ih (by omega)
    have hfin : (⟨idx + 1, Nat.succ_lt_succ hlt⟩ : Fin (q.natDegree + 1)) =
        ⟨q.natDegree - r, by omega⟩ := Fin.ext hnext
    rw [hfin, hnext] at h3
    refine ⟨st + ((horner q n (idx + 1) * (2 * n + 3) + 1) +
        (horner q n (idx + 1) + 1) + 1), ?_, ?_⟩
    · have hb : horner q n (idx + 1) ≤ q.eval (n + 1) :=
        horner_le_eval_succ q n (idx + 1) (by omega)
      have hmul : horner q n (idx + 1) * (2 * n + 4) ≤ q.eval (n + 1) * (2 * n + 4) :=
        Nat.mul_le_mul_right _ hb
      have hstep : (horner q n (idx + 1) * (2 * n + 3) + 1) +
          (horner q n (idx + 1) + 1) + 1 = horner q n (idx + 1) * (2 * n + 4) + 3 := by ring
      have hmul2 : (r + 1) * (q.eval (n + 1) * (2 * n + 4) + 3) =
          r * (q.eval (n + 1) * (2 * n + 4) + 3) + (q.eval (n + 1) * (2 * n + 4) + 3) := by ring
      omega
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one, h1, h2]
      rw [hnext, h3]
      exact hrest

private lemma run_drainX (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a xl wl xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[xl.length + 1]
      (some { l := some (.inr .drainX), var := (M.initialState, none),
              stk := mk M [] a xl wl xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .cmpW), var := (M.initialState, none),
             stk := mk M [] a [] wl xwl vl b [] [] (fun _ => []) } := by
  induction xl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .drainX), var := (M.initialState, none),
                stk := mk M [] a (c :: cs) wl xwl vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .drainX), var := (M.initialState, none),
               stk := mk M [] a cs wl xwl vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_cmpW_le (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a xwl vl : List Bool) (m B : ℕ) (h : m ≤ B) :
    (flip bind (N M p q eIn eOut).step)^[m + 1]
      (some { l := some (.inr .cmpW), var := (M.initialState, none),
              stk := mk M [] a [] (List.replicate m true) xwl vl (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .okDrainBud1), var := (M.initialState, none),
             stk := mk M [] a [] [] xwl vl (List.replicate (B - m) true) [] [] (fun _ => []) } := by
  induction m generalizing B with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    cases B with
    | zero => omega
    | succ B =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut).step
          (some { l := some (.inr .cmpW), var := (M.initialState, none),
                  stk := mk M [] a [] (List.replicate (m + 1) true) xwl vl
                    (List.replicate (B + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpW), var := (M.initialState, none),
                 stk := mk M [] a [] (List.replicate m true) xwl vl (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih B (by omega)]; simp

private lemma run_cmpW_gt (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a xwl vl : List Bool) (m B : ℕ) (h : B < m) :
    (flip bind (N M p q eIn eOut).step)^[B + 1]
      (some { l := some (.inr .cmpW), var := (M.initialState, none),
              stk := mk M [] a [] (List.replicate m true) xwl vl (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .fInp), var := (M.initialState, none),
             stk := mk M [] a [] (List.replicate (m - B - 1) true) xwl vl [] [] []
               (fun _ => []) } := by
  induction B generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.replicate_succ, List.replicate_zero, List.head?, List.tail,
        Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ B ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut).step
          (some { l := some (.inr .cmpW), var := (M.initialState, none),
                  stk := mk M [] a [] (List.replicate (m + 1) true) xwl vl
                    (List.replicate (B + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpW), var := (M.initialState, none),
                 stk := mk M [] a [] (List.replicate m true) xwl vl (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih m (by omega)]; simp

private lemma run_okDrainBud1 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[b.length + 1]
      (some { l := some (.inr .okDrainBud1), var := (M.initialState, none),
              stk := mk M [] a [] [] xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr (.qAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none),
             stk := mk M [] a [] [] xwl vl [] [] [] (fun _ => []) } := by
  induction b with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .okDrainBud1), var := (M.initialState, none),
                stk := mk M [] a [] [] xwl vl (c :: cs) [] [] (fun _ => []) }) =
        some { l := some (.inr .okDrainBud1), var := (M.initialState, none),
               stk := mk M [] a [] [] xwl vl cs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_drainXW (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[xwl.length + 1]
      (some { l := some (.inr .drainXW), var := (M.initialState, none),
              stk := mk M [] a [] [] xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .cmpV), var := (M.initialState, none),
             stk := mk M [] a [] [] [] vl b [] [] (fun _ => []) } := by
  induction xwl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .drainXW), var := (M.initialState, none),
                stk := mk M [] a [] [] (c :: cs) vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .drainXW), var := (M.initialState, none),
               stk := mk M [] a [] [] cs vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_cmpV_le (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (m B : ℕ) (h : m ≤ B) :
    (flip bind (N M p q eIn eOut).step)^[m + 1]
      (some { l := some (.inr .cmpV), var := (M.initialState, none),
              stk := mk M [] a [] [] [] (List.replicate m true) (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .okDrainBud2), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] (List.replicate (B - m) true) [] [] (fun _ => []) } := by
  induction m generalizing B with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    cases B with
    | zero => omega
    | succ B =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut).step
          (some { l := some (.inr .cmpV), var := (M.initialState, none),
                  stk := mk M [] a [] [] [] (List.replicate (m + 1) true)
                    (List.replicate (B + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpV), var := (M.initialState, none),
                 stk := mk M [] a [] [] [] (List.replicate m true) (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih B (by omega)]; simp

private lemma run_cmpV_gt (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (m B : ℕ) (h : B < m) :
    (flip bind (N M p q eIn eOut).step)^[B + 1]
      (some { l := some (.inr .cmpV), var := (M.initialState, none),
              stk := mk M [] a [] [] [] (List.replicate m true) (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .fInp), var := (M.initialState, none),
             stk := mk M [] a [] [] [] (List.replicate (m - B - 1) true) [] [] []
               (fun _ => []) } := by
  induction B generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.replicate_succ, List.replicate_zero, List.head?, List.tail,
        Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ B ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p q eIn eOut).step
          (some { l := some (.inr .cmpV), var := (M.initialState, none),
                  stk := mk M [] a [] [] [] (List.replicate (m + 1) true)
                    (List.replicate (B + 1) true) [] [] (fun _ => []) }) =
          some { l := some (.inr .cmpV), var := (M.initialState, none),
                 stk := mk M [] a [] [] [] (List.replicate m true) (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih m (by omega)]; simp

private lemma run_okDrainBud2 (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[b.length + 1]
      (some { l := some (.inr .okDrainBud2), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] b [] [] (fun _ => []) }) =
      some { l := some (.inr .mv), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] [] [] [] (fun _ => []) } := by
  induction b with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .okDrainBud2), var := (M.initialState, none),
                stk := mk M [] a [] [] [] [] (c :: cs) [] [] (fun _ => []) }) =
        some { l := some (.inr .okDrainBud2), var := (M.initialState, none),
               stk := mk M [] a [] [] [] [] cs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_mv (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M p q eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .mv), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] [] [] [] [] [] [] []
               (update (fun _ => []) M.k₀ (a.reverse.map eIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .mv), var := (M.initialState, none),
                stk := mk M [] (c :: cs) [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mv), var := (M.initialState, none),
               stk := mk M [] cs [] [] [] [] [] [] []
                 (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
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

private lemma run_fAcc (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .fAcc), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] [] [] [] (fun _ => []) }) =
      some (haltList (N M p q eIn eOut) [eOut.symm false]) := by
  induction a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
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
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fAcc), var := (M.initialState, none),
                stk := mk M [] (c :: cs) [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .fAcc), var := (M.initialState, none),
               stk := mk M [] cs [] [] [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fBud (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[b.length + 1]
      (some { l := some (.inr .fBud), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] b [] [] (fun _ => []) }) =
      some { l := some (.inr .fAcc), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] [] [] [] (fun _ => []) } := by
  induction b with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fBud), var := (M.initialState, none),
                stk := mk M [] a [] [] [] [] (c :: cs) [] [] (fun _ => []) }) =
        some { l := some (.inr .fBud), var := (M.initialState, none),
               stk := mk M [] a [] [] [] [] cs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fV (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[vl.length + 1]
      (some { l := some (.inr .fV), var := (M.initialState, none),
              stk := mk M [] a [] [] [] vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .fBud), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] b [] [] (fun _ => []) } := by
  induction vl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fV), var := (M.initialState, none),
                stk := mk M [] a [] [] [] (c :: cs) b [] [] (fun _ => []) }) =
        some { l := some (.inr .fV), var := (M.initialState, none),
               stk := mk M [] a [] [] [] cs b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fXW (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[xwl.length + 1]
      (some { l := some (.inr .fXW), var := (M.initialState, none),
              stk := mk M [] a [] [] xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .fV), var := (M.initialState, none),
             stk := mk M [] a [] [] [] vl b [] [] (fun _ => []) } := by
  induction xwl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fXW), var := (M.initialState, none),
                stk := mk M [] a [] [] (c :: cs) vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .fXW), var := (M.initialState, none),
               stk := mk M [] a [] [] cs vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fW (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a wl xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[wl.length + 1]
      (some { l := some (.inr .fW), var := (M.initialState, none),
              stk := mk M [] a [] wl xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .fXW), var := (M.initialState, none),
             stk := mk M [] a [] [] xwl vl b [] [] (fun _ => []) } := by
  induction wl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fW), var := (M.initialState, none),
                stk := mk M [] a [] (c :: cs) xwl vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .fW), var := (M.initialState, none),
               stk := mk M [] a [] cs xwl vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fX (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (a xl wl xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[xl.length + 1]
      (some { l := some (.inr .fX), var := (M.initialState, none),
              stk := mk M [] a xl wl xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .fW), var := (M.initialState, none),
             stk := mk M [] a [] wl xwl vl b [] [] (fun _ => []) } := by
  induction xl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fX), var := (M.initialState, none),
                stk := mk M [] a (c :: cs) wl xwl vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .fX), var := (M.initialState, none),
               stk := mk M [] a cs wl xwl vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_fInp (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (i a xl wl xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[i.length + 1]
      (some { l := some (.inr .fInp), var := (M.initialState, none),
              stk := mk M i a xl wl xwl vl b [] [] (fun _ => []) }) =
      some { l := some (.inr .fX), var := (M.initialState, none),
             stk := mk M [] a xl wl xwl vl b [] [] (fun _ => []) } := by
  induction i with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p q eIn eOut).step
        (some { l := some (.inr .fInp), var := (M.initialState, none),
                stk := mk M (c :: cs) a xl wl xwl vl b [] [] (fun _ => []) }) =
        some { l := some (.inr .fInp), var := (M.initialState, none),
               stk := mk M cs a xl wl xwl vl b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_failAll (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (i a xl wl xwl vl b : List Bool) :
    (flip bind (N M p q eIn eOut).step)^[
        (a.length + 1) + (b.length + 1) + (vl.length + 1) + (xwl.length + 1) +
        (wl.length + 1) + (xl.length + 1) + (i.length + 1)]
      (some { l := some (.inr .fInp), var := (M.initialState, none),
              stk := mk M i a xl wl xwl vl b [] [] (fun _ => []) }) =
      some (haltList (N M p q eIn eOut) [eOut.symm false]) := by
  rw [Function.iterate_add_apply, run_fInp, Function.iterate_add_apply, run_fX,
    Function.iterate_add_apply, run_fW, Function.iterate_add_apply, run_fXW,
    Function.iterate_add_apply, run_fV, Function.iterate_add_apply, run_fBud]
  exact run_fAcc M p q eIn eOut a

private lemma undelimit_eq_some_iff (t w v : List Bool) :
    undelimit t = some (w, v) → t = delimit w ++ v := by
  generalize hlen : t.length = n
  induction n using Nat.strong_induction_on generalizing t w v with
  | h n ih =>
    intro h
    cases t with
    | nil => simp [undelimit] at h
    | cons c ts =>
      cases c with
      | false =>
        simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | true =>
        cases ts with
        | nil => simp [undelimit] at h
        | cons b ts' =>
          simp only [undelimit, Option.map_eq_some_iff] at h
          obtain ⟨⟨w', v'⟩, hu, hpair⟩ := h
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          rw [ih ts'.length (by simp at hlen; omega) ts' w' v' rfl hu]
          rfl

private lemma lC_initList (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none),
       stk := mk M [] [] [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ (l.map eIn.symm)) } :
      (N M p q eIn eOut).Cfg) =
      lC M p q eIn eOut (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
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

private lemma lC_haltList (M : FinTM2) (p q : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (out : List (M.Γ M.k₁)) :
    lC M p q eIn eOut (haltList M out) = haltList (N M p q eIn eOut) out := by
  simp only [haltList, lC, N, Option.map_none]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : s = M.k₁
    · subst h; simp [mk]; try rfl
    · simp [mk, h]

private lemma len_dPref (l : List Bool) : (dPref l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [dPref, ih]; omega

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp [ih]; omega

private lemma poly_eval_mono (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    f.eval a ≤ f.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end OMA.NPneCoNPR12H2

open OMA.NPneCoNPR12H2 in
theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R13.H2 := by
  intro p q R ⟨M⟩
  let Bp : Polynomial ℕ := p.comp (X + 1)
  let Bq : Polynomial ℕ := q.comp (X + 1)
  let T : Polynomial ℕ :=
    C (p.natDegree + 1) * (Bp * (2 * X + 5) + 4) +
    C (q.natDegree + 1) * (Bq * (2 * X + 5) + 4) +
    12 * X + 30 + M.time.comp (2 * X + 6)
  refine ⟨{
    tm := N M.tm p q M.inputAlphabet M.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := T
    outputsFun := fun xt => ?_
  }⟩
  rcases xt with ⟨x, t⟩
  change TM2OutputsInTime (N M.tm p q M.inputAlphabet M.outputAlphabet)
    (List.map id (delimit (bitEncode x) ++ bitEncode t))
    (some (List.map M.outputAlphabet.invFun
      [match undelimit t with
       | none => false
       | some (w, v) => decide (w.length ≤ p.eval x.length) &&
           decide (v.length ≤ q.eval (delimit x ++ w).length) && R (delimit x ++ w, v)]))
    (T.eval (delimit (bitEncode x) ++ bitEncode t).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ T.eval (delimit (bitEncode x) ++ bitEncode t).length,
      (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[n]
        (some (initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode t))) =
      some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
        (List.map M.outputAlphabet.invFun
          [match undelimit t with
           | none => false
           | some (w, v) => decide (w.length ≤ p.eval x.length) &&
               decide (v.length ≤ q.eval (delimit x ++ w).length) && R (delimit x ++ w, v)])) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
      (delimit (bitEncode x) ++ bitEncode t) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (delimit (bitEncode x) ++ bitEncode t) [] [] [] [] [] [] [] []
          (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  have h1 := run_px M.tm p q M.inputAlphabet M.outputAlphabet x (bitEncode t) [] [] []
  simp only [List.append_nil] at h1
  set L := (delimit (bitEncode x) ++ bitEncode t).length with hLdef
  have hL : L = 6 * x.length + 1 + 3 * t.length := by
    simp only [hLdef, List.length_append, length_delimit, len_bitEncode_list]; omega
  have hT : T.eval L =
      (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) +
      (q.natDegree + 1) * (q.eval (L + 1) * (2 * L + 5) + 4) +
      12 * L + 30 + M.time.eval (2 * L + 6) := by
    simp only [T, Bp, Bq, eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_one, eval_ofNat]
  cases hu : undelimit t with
  | none =>
    obtain ⟨stW, acc', wl', xwl', hstW, hacc', hwl', hxwl', h2⟩ :=
      run_pw_none M.tm p q M.inputAlphabet M.outputAlphabet t
        (dPref (bitEncode (delimit x))).reverse
        (List.replicate x.length true) [] (List.replicate (delimit x).length true) hu
    have h3 := run_failAll M.tm p q M.inputAlphabet M.outputAlphabet
      [] acc' (List.replicate x.length true) wl' xwl' [] []
    have hrun : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
        ((acc'.length + 1) + (0 + 1) + (0 + 1) + (xwl'.length + 1) +
        (wl'.length + 1) + (x.length + 1) + (0 + 1)) + stW + (x.length + 1)]
        (some (initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode t))) =
        some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
          (List.map M.outputAlphabet.invFun [false])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2]
      change _ = some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet) [M.outputAlphabet.symm false]); simpa only [List.length_nil, List.length_replicate] using h3
    refine ⟨_, ?_, hrun⟩
    have hacc0 : (dPref (bitEncode (delimit x))).reverse.length = 12 * x.length + 6 := by
      simp only [List.length_reverse, len_dPref, len_bitEncode_list, length_delimit]; omega
    simp only [List.length_nil, List.length_replicate, length_delimit, hacc0, add_zero]
      at hacc' hwl' hxwl'
    rw [hT]
    omega
  | some wv =>
    rcases wv with ⟨w, v⟩
    have ht : t = delimit w ++ v := undelimit_eq_some_iff t w v hu
    have htLen : t.length = 2 * w.length + 1 + v.length := by
      rw [ht]; simp [length_delimit]
    have h2 := run_pw_some M.tm p q M.inputAlphabet M.outputAlphabet w v
      (dPref (bitEncode (delimit x))).reverse
      (List.replicate x.length true) [] (List.replicate (delimit x).length true)
    simp only [List.append_nil, ← List.replicate_add] at h2
    have hxw_len : w.length + (delimit x).length = (delimit x ++ w).length := by
      simp [Nat.add_comm]
    rw [hxw_len] at h2
    have h3 := run_pv M.tm p q M.inputAlphabet M.outputAlphabet v
      (false :: (dPref (bitEncode w)).reverse ++ (dPref (bitEncode (delimit x))).reverse)
      (List.replicate x.length true) (List.replicate w.length true)
      (List.replicate (delimit x ++ w).length true) []
    simp only [List.append_nil] at h3
    set enc := delimit (bitEncode (delimit x ++ w)) ++ bitEncode v with henc
    have hacc_eq : (bitEncode v).reverse ++
        (false :: (dPref (bitEncode w)).reverse ++ (dPref (bitEncode (delimit x))).reverse) =
        enc.reverse := by
      have hd : delimit (bitEncode (delimit x ++ w)) =
          dPref (bitEncode (delimit x)) ++ dPref (bitEncode w) ++ [false] := by
        rw [bitEncode_append, delimit_append, ← List.append_nil (bitEncode w), delimit_append]
        simp [delimit, List.append_assoc]
      rw [henc, hd, List.reverse_append, List.reverse_append, List.reverse_append]
      simp [List.append_assoc]
    rw [hacc_eq] at h3
    obtain ⟨stP, hstP, h4⟩ := run_hornerP M.tm p q M.inputAlphabet M.outputAlphabet
      enc.reverse (List.replicate w.length true) (List.replicate (delimit x ++ w).length true)
      (List.replicate v.length true) x.length p.natDegree le_rfl
    simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at h4
    have h5 := run_drainX M.tm p q M.inputAlphabet M.outputAlphabet
      enc.reverse (List.replicate x.length true) (List.replicate w.length true)
      (List.replicate (delimit x ++ w).length true) (List.replicate v.length true)
      (List.replicate (p.eval x.length) true)
    simp only [List.length_replicate] at h5
    have hencLen : enc.length = 12 * x.length + 6 * w.length + 3 * v.length + 7 := by
      simp only [henc, List.length_append, length_delimit, len_bitEncode_list]; omega
    have hxw_le : (delimit x ++ w).length ≤ L := by
      simp only [List.length_append, length_delimit]; omega
    have hpe : p.eval x.length ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
    have hpe1 : p.eval (x.length + 1) ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
    have hstP_le : stP ≤ p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + 1 := by
      have hmul1 : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (L + 1) * (2 * L + 5) :=
        Nat.mul_le_mul hpe1 (by omega)
      have hmul2 : p.natDegree * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
          p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsplitP : (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) =
        p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + (p.eval (L + 1) * (2 * L + 5) + 4) := by
      ring
    have hpe_mul : p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 5) :=
      Nat.le_mul_of_pos_right _ (by omega)
    by_cases hwle : w.length ≤ p.eval x.length
    · have h6 := run_cmpW_le M.tm p q M.inputAlphabet M.outputAlphabet
        enc.reverse (List.replicate (delimit x ++ w).length true) (List.replicate v.length true)
        w.length (p.eval x.length) hwle
      have h7 := run_okDrainBud1 M.tm p q M.inputAlphabet M.outputAlphabet
        enc.reverse (List.replicate (delimit x ++ w).length true) (List.replicate v.length true)
        (List.replicate (p.eval x.length - w.length) true)
      simp only [List.length_replicate] at h7
      obtain ⟨stQ, hstQ, h8⟩ := run_hornerQ M.tm p q M.inputAlphabet M.outputAlphabet
        enc.reverse (List.replicate v.length true) (delimit x ++ w).length q.natDegree le_rfl
      simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at h8
      have h9 := run_drainXW M.tm p q M.inputAlphabet M.outputAlphabet
        enc.reverse (List.replicate (delimit x ++ w).length true) (List.replicate v.length true)
        (List.replicate (q.eval (delimit x ++ w).length) true)
      simp only [List.length_replicate] at h9
      have hqe : q.eval (delimit x ++ w).length ≤ q.eval (L + 1) :=
        poly_eval_mono q (by omega)
      have hqe1 : q.eval ((delimit x ++ w).length + 1) ≤ q.eval (L + 1) :=
        poly_eval_mono q (by omega)
      have hstQ_le : stQ ≤ q.natDegree * (q.eval (L + 1) * (2 * L + 5) + 4) + 1 := by
        have hmul1 : q.eval ((delimit x ++ w).length + 1) * (2 * (delimit x ++ w).length + 4) ≤
            q.eval (L + 1) * (2 * L + 5) := Nat.mul_le_mul hqe1 (by omega)
        have hmul2 : q.natDegree *
            (q.eval ((delimit x ++ w).length + 1) * (2 * (delimit x ++ w).length + 4) + 3) ≤
            q.natDegree * (q.eval (L + 1) * (2 * L + 5) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsplitQ : (q.natDegree + 1) * (q.eval (L + 1) * (2 * L + 5) + 4) =
          q.natDegree * (q.eval (L + 1) * (2 * L + 5) + 4) + (q.eval (L + 1) * (2 * L + 5) + 4) := by
        ring
      have hqe_mul : q.eval (L + 1) ≤ q.eval (L + 1) * (2 * L + 5) :=
        Nat.le_mul_of_pos_right _ (by omega)
      by_cases hvle : v.length ≤ q.eval (delimit x ++ w).length
      · have h10 := run_cmpV_le M.tm p q M.inputAlphabet M.outputAlphabet
          enc.reverse v.length (q.eval (delimit x ++ w).length) hvle
        have h11 := run_okDrainBud2 M.tm p q M.inputAlphabet M.outputAlphabet
          enc.reverse (List.replicate (q.eval (delimit x ++ w).length - v.length) true)
        simp only [List.length_replicate] at h11
        have h12 := run_mv M.tm p q M.inputAlphabet M.outputAlphabet enc.reverse []
        have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
          funext j; by_cases h : j = M.tm.k₀
          · subst h; simp [update]
          · simp [update, h]
        rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h12
        obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun (delimit x ++ w, v)
        have h13 := iter_lC M.tm p q M.inputAlphabet M.outputAlphabet k
          (some (initList M.tm (List.map M.inputAlphabet.invFun enc)))
        have hrun : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
            k + (enc.reverse.length + 1) +
            (q.eval (delimit x ++ w).length - v.length + 1) + (v.length + 1) +
            ((delimit x ++ w).length + 1) + stQ +
            (p.eval x.length - w.length + 1) + (w.length + 1) +
            (x.length + 1) + stP + (v.length + 1) + (w.length + 1) + (x.length + 1)]
            (some (initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
              (delimit (bitEncode x) ++ bitEncode t))) =
            some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
              (List.map M.outputAlphabet.invFun
                [decide (w.length ≤ p.eval x.length) &&
                 decide (v.length ≤ q.eval (delimit x ++ w).length) &&
                 R (delimit x ++ w, v)])) := by
          rw [hinit, Function.iterate_add_apply, h1, ht, Function.iterate_add_apply, h2,
            Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
            Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
            Function.iterate_add_apply, h7, Function.iterate_add_apply, h8,
            Function.iterate_add_apply, h9, Function.iterate_add_apply, h10,
            Function.iterate_add_apply, h11, Function.iterate_add_apply, h12]
          change (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[k]
            (Option.map (lC M.tm p q M.inputAlphabet M.outputAlphabet) (some _)) = _
          have hout : List.map M.outputAlphabet.invFun
              [decide (w.length ≤ p.eval x.length) &&
               decide (v.length ≤ q.eval (delimit x ++ w).length) &&
               R (delimit x ++ w, v)] =
              List.map M.outputAlphabet.invFun [R (delimit x ++ w, v)] := by
            simp only [hwle, hvle, decide_true, Bool.true_and]
          exact h13.trans
            ((congrArg (Option.map (lC M.tm p q M.inputAlphabet M.outputAlphabet)) hk).trans
              ((congrArg some (lC_haltList M.tm p q M.inputAlphabet M.outputAlphabet _)).trans
                (congrArg (fun u => some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet) u))
                  hout.symm)))
        refine ⟨_, ?_, hrun⟩
        have hkl' : k ≤ M.time.eval enc.length := hkl
        have hk_le : k ≤ M.time.eval (2 * L + 6) :=
          le_trans hkl' (poly_eval_mono M.time (by omega))
        rw [hT, hsplitP, hsplitQ, List.length_reverse]
        omega
      · have hvgt : q.eval (delimit x ++ w).length < v.length := Nat.lt_of_not_ge hvle
        have h10 := run_cmpV_gt M.tm p q M.inputAlphabet M.outputAlphabet
          enc.reverse v.length (q.eval (delimit x ++ w).length) hvgt
        have h11 := run_failAll M.tm p q M.inputAlphabet M.outputAlphabet
          [] enc.reverse [] [] [] (List.replicate (v.length - q.eval (delimit x ++ w).length - 1) true) []
        have hrun : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
            ((enc.reverse.length + 1) + (0 + 1) +
            (v.length - q.eval (delimit x ++ w).length - 1 + 1) + (0 + 1) + (0 + 1) + (0 + 1) +
            (0 + 1)) + (q.eval (delimit x ++ w).length + 1) +
            ((delimit x ++ w).length + 1) + stQ +
            (p.eval x.length - w.length + 1) + (w.length + 1) +
            (x.length + 1) + stP + (v.length + 1) + (w.length + 1) + (x.length + 1)]
            (some (initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
              (delimit (bitEncode x) ++ bitEncode t))) =
            some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
              (List.map M.outputAlphabet.invFun
                [decide (w.length ≤ p.eval x.length) &&
                 decide (v.length ≤ q.eval (delimit x ++ w).length) &&
                 R (delimit x ++ w, v)])) := by
          rw [hinit, Function.iterate_add_apply, h1, ht, Function.iterate_add_apply, h2,
            Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
            Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
            Function.iterate_add_apply, h7, Function.iterate_add_apply, h8,
            Function.iterate_add_apply, h9, Function.iterate_add_apply, h10]
          have hout : List.map M.outputAlphabet.invFun
              [decide (w.length ≤ p.eval x.length) &&
               decide (v.length ≤ q.eval (delimit x ++ w).length) &&
               R (delimit x ++ w, v)] =
              [M.outputAlphabet.symm false] := by
            simp only [hwle, hvle, decide_true, decide_false, Bool.true_and, Bool.false_and,
              List.map_cons, List.map_nil]
            rfl
          have h11' : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
              (enc.reverse.length + 1) + (0 + 1) +
              (v.length - q.eval (delimit x ++ w).length - 1 + 1) + (0 + 1) + (0 + 1) + (0 + 1) +
              (0 + 1)]
              (some { l := some (.inr .fInp), var := (M.tm.initialState, none),
                      stk := mk M.tm [] enc.reverse [] [] []
                        (List.replicate (v.length - q.eval (delimit x ++ w).length - 1) true)
                        [] [] [] (fun _ => []) }) =
              some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
                [M.outputAlphabet.symm false]) := by
            simpa only [List.length_nil, List.length_replicate] using h11
          exact h11'.trans
            (congrArg (fun u => some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet) u))
              hout.symm)
        refine ⟨_, ?_, hrun⟩
        rw [hT, hsplitP, hsplitQ, List.length_reverse]
        omega
    · have hwgt : p.eval x.length < w.length := Nat.lt_of_not_ge hwle
      have h6 := run_cmpW_gt M.tm p q M.inputAlphabet M.outputAlphabet
        enc.reverse (List.replicate (delimit x ++ w).length true) (List.replicate v.length true)
        w.length (p.eval x.length) hwgt
      have h7 := run_failAll M.tm p q M.inputAlphabet M.outputAlphabet
        [] enc.reverse [] (List.replicate (w.length - p.eval x.length - 1) true)
        (List.replicate (delimit x ++ w).length true) (List.replicate v.length true) []
      have hrun : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
          ((enc.reverse.length + 1) + (0 + 1) + (v.length + 1) +
          ((delimit x ++ w).length + 1) + (w.length - p.eval x.length - 1 + 1) + (0 + 1) +
          (0 + 1)) + (p.eval x.length + 1) + (x.length + 1) + stP +
          (v.length + 1) + (w.length + 1) + (x.length + 1)]
          (some (initList (N M.tm p q M.inputAlphabet M.outputAlphabet)
            (delimit (bitEncode x) ++ bitEncode t))) =
          some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
            (List.map M.outputAlphabet.invFun
              [decide (w.length ≤ p.eval x.length) &&
               decide (v.length ≤ q.eval (delimit x ++ w).length) &&
               R (delimit x ++ w, v)])) := by
        rw [hinit, Function.iterate_add_apply, h1, ht, Function.iterate_add_apply, h2,
          Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
          Function.iterate_add_apply, h5, Function.iterate_add_apply, h6]
        have hout : List.map M.outputAlphabet.invFun
            [decide (w.length ≤ p.eval x.length) &&
             decide (v.length ≤ q.eval (delimit x ++ w).length) &&
             R (delimit x ++ w, v)] =
            [M.outputAlphabet.symm false] := by
          simp only [hwle, decide_false, Bool.false_and, List.map_cons, List.map_nil]
          rfl
        have h7' : (flip bind (N M.tm p q M.inputAlphabet M.outputAlphabet).step)^[
            (enc.reverse.length + 1) + (0 + 1) + (v.length + 1) +
            ((delimit x ++ w).length + 1) + (w.length - p.eval x.length - 1 + 1) + (0 + 1) +
            (0 + 1)]
            (some { l := some (.inr .fInp), var := (M.tm.initialState, none),
                    stk := mk M.tm [] enc.reverse []
                      (List.replicate (w.length - p.eval x.length - 1) true)
                      (List.replicate (delimit x ++ w).length true)
                      (List.replicate v.length true) [] [] [] (fun _ => []) }) =
            some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet)
              [M.outputAlphabet.symm false]) := by
          simpa only [List.length_nil, List.length_replicate] using h7
        exact h7'.trans
          (congrArg (fun u => some (haltList (N M.tm p q M.inputAlphabet M.outputAlphabet) u))
            hout.symm)
      refine ⟨_, ?_, hrun⟩
      rw [hT, hsplitP, List.length_reverse]
      omega
