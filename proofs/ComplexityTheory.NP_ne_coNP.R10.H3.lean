import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R10

-- Step ComplexityTheory.NP_ne_coNP.R10.H3: linear-time map + degree-<k length check + O(n^k) verifier runs in O(n^k)
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPneCoNPR10H3

private inductive Aux | inp | acc | fInp | wCopy | wLen | nStk | bud | tmp | nTmp
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .fInp, .wCopy, .wLen, .nStk, .bud, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (q : Polynomial ℕ)
  | px | pw | mvF | readF
  | hAdd (j : Fin (q.natDegree + 1))
  | hMulMove (j : Fin q.natDegree)
  | hMulOuter (j : Fin q.natDegree)
  | hMulCopy (j : Fin q.natDegree)
  | hMulRest (j : Fin q.natDegree)
  | drainN | cmp | okDrainBud | revW | appW | mvS
  | failW | failWC | failAcc
  deriving DecidableEq

private def phEquiv (q : Polynomial ℕ) :
    Ph q ≃ Fin 13 ⊕ Fin (q.natDegree + 1) ⊕ (Fin 4 × Fin q.natDegree) where
  toFun
    | .px => .inl 0
    | .pw => .inl 1
    | .mvF => .inl 2
    | .readF => .inl 3
    | .drainN => .inl 4
    | .cmp => .inl 5
    | .okDrainBud => .inl 6
    | .revW => .inl 7
    | .appW => .inl 8
    | .mvS => .inl 9
    | .failW => .inl 10
    | .failWC => .inl 11
    | .failAcc => .inl 12
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j))
    | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j))
    | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .pw
    | .inl ⟨2, _⟩ => .mvF
    | .inl ⟨3, _⟩ => .readF
    | .inl ⟨4, _⟩ => .drainN
    | .inl ⟨5, _⟩ => .cmp
    | .inl ⟨6, _⟩ => .okDrainBud
    | .inl ⟨7, _⟩ => .revW
    | .inl ⟨8, _⟩ => .appW
    | .inl ⟨9, _⟩ => .mvS
    | .inl ⟨10, _⟩ => .failW
    | .inl ⟨11, _⟩ => .failWC
    | .inl ⟨12, _⟩ => .failAcc
    | .inl ⟨_ + 13, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j
    | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j
    | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
    | .inr (.inr (⟨_ + 4, h⟩, _)) => absurd h (by omega)
  left_inv := by
    rintro (_ | _ | _ | _ | j | j | j | j | j | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (q : Polynomial ℕ) : Fintype (Ph q) :=
  Fintype.ofEquiv _ (phEquiv q).symm

private abbrev G (MF MS : FinTM2) : Aux ⊕ MF.K ⊕ MS.K → Type :=
  fun k => Sum.casesOn k (fun _ => Bool) (fun k' => Sum.casesOn k' MF.Γ MS.Γ)

private def lSF (MF MS : FinTM2) (q : Polynomial ℕ) :
    TM2.Stmt MF.Γ MF.Λ MF.σ →
    TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool)
  | .push k f s => .push (.inr (.inl k)) (fun v => f v.1) (lSF MF MS q s)
  | .peek k f s => .peek (.inr (.inl k)) (fun v o => (f v.1 o, v.2)) (lSF MF MS q s)
  | .pop k f s => .pop (.inr (.inl k)) (fun v o => (f v.1 o, v.2)) (lSF MF MS q s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lSF MF MS q s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lSF MF MS q s₁) (lSF MF MS q s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr (.inr .readF)

private def lSS (MF MS : FinTM2) (q : Polynomial ℕ) :
    TM2.Stmt MS.Γ MS.Λ MS.σ →
    TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool)
  | .push k f s => .push (.inr (.inr k)) (fun v => f v.2.1) (lSS MF MS q s)
  | .peek k f s => .peek (.inr (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lSS MF MS q s)
  | .pop k f s => .pop (.inr (.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lSS MF MS q s)
  | .load f s => .load (fun v => (v.1, f v.2.1, v.2.2)) (lSS MF MS q s)
  | .branch f s₁ s₂ => .branch (fun v => f v.2.1) (lSS MF MS q s₁) (lSS MF MS q s₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .halt

private def pushMany (MF MS : FinTM2) (q : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool) →
    TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool)
  | 0, s => s
  | m + 1, s => .push (.inl k) (fun _ => true) (pushMany MF MS q k m s)

private def prg (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) :
    MF.Λ ⊕ MS.Λ ⊕ Ph q →
    TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool)
  | .inl l => lSF MF MS q (MF.m l)
  | .inr (.inl l) => lSS MF MS q (MS.m l)
  | .inr (.inr .px) =>
    .pop (.inl .inp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, v.2.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .fInp) (fun _ => true) <|
         .push (.inl .fInp) (fun v => v.2.2.getD false) <|
         .push (.inl .fInp) (fun _ => false) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .px))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .pw))
  | .inr (.inr .pw) =>
    .pop (.inl .inp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, v.2.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .wCopy) (fun _ => true) <|
         .push (.inl .wCopy) (fun v => v.2.2.getD false) <|
         .push (.inl .wCopy) (fun _ => false) <|
         .push (.inl .wLen) (fun _ => true) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .pw))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .mvF))
  | .inr (.inr .mvF) =>
    .pop (.inl .fInp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inr (.inl MF.k₀)) (fun v => eFIn.symm (v.2.2.getD false)) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .mvF))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inl MF.main)
  | .inr (.inr .readF) =>
    .pop (.inr (.inl MF.k₁)) (fun v o => (v.1, v.2.1, o.map eFOut)) <|
      .branch (fun v => v.2.2 == some true)
        (.pop (.inr (.inl MF.k₁)) (fun v o => (v.1, v.2.1, o.map eFOut)) <|
         .pop (.inr (.inl MF.k₁)) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.2.getD false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .readF))
        (.push (.inl .acc) (fun _ => false) <|
         .load (fun v => (MF.initialState, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  | .inr (.inr (.hAdd j)) =>
    pushMany MF MS q .bud (q.coeff (q.natDegree - j.val)) <|
      if h : j.val < q.natDegree then
        .goto fun _ => .inr (.inr (.hMulMove ⟨j.val, h⟩))
      else
        .goto fun _ => .inr (.inr .drainN)
  | .inr (.inr (.hMulMove j)) =>
    .pop (.inl .bud) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulMove j)))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulOuter j)))
  | .inr (.inr (.hMulOuter j)) =>
    .pop (.inl .tmp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulCopy j)))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))
  | .inr (.inr (.hMulCopy j)) =>
    .pop (.inl .nStk) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl .bud) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulCopy j)))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulRest j)))
  | .inr (.inr (.hMulRest j)) =>
    .pop (.inl .nTmp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulRest j)))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr (.hMulOuter j)))
  | .inr (.inr .drainN) =>
    .pop (.inl .nStk) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .drainN))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .cmp))
  | .inr (.inr .cmp) =>
    .pop (.inl .wLen) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.pop (.inl .bud) (fun v o => (v.1, v.2.1, o)) <|
         .branch (fun v => v.2.2.isSome)
           (.load (fun v => (v.1, v.2.1, none)) <|
            .goto fun _ => .inr (.inr .cmp))
           (.load (fun v => (v.1, v.2.1, none)) <|
            .goto fun _ => .inr (.inr .failW)))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .okDrainBud))
  | .inr (.inr .okDrainBud) =>
    .pop (.inl .bud) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .okDrainBud))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .revW))
  | .inr (.inr .revW) =>
    .pop (.inl .wCopy) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl .tmp) (fun v => v.2.2.getD false) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .revW))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .appW))
  | .inr (.inr .appW) =>
    .pop (.inl .tmp) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl .acc) (fun v => v.2.2.getD false) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .appW))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .mvS))
  | .inr (.inr .mvS) =>
    .pop (.inl .acc) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inr (.inr MS.k₀)) (fun v => eSIn.symm (v.2.2.getD false)) <|
         .load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .mvS))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inl MS.main))
  | .inr (.inr .failW) =>
    .pop (.inl .wLen) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .failW))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .failWC))
  | .inr (.inr .failWC) =>
    .pop (.inl .wCopy) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .failWC))
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .failAcc))
  | .inr (.inr .failAcc) =>
    .pop (.inl .acc) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) <|
         .goto fun _ => .inr (.inr .failAcc))
        (.push (.inr (.inr MS.k₁)) (fun _ => eSOut.symm false) <|
         .load (fun v => (v.1, v.2.1, none)) <| .halt)

private def N (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) : FinTM2 :=
  letI := MF.kFin
  letI := MF.ΛFin
  letI := MF.σFin
  letI := MS.kFin
  letI := MS.ΛFin
  letI := MS.σFin
  { K := Aux ⊕ MF.K ⊕ MS.K
    k₀ := .inl .inp
    k₁ := .inr (.inr MS.k₁)
    Γ := G MF MS
    Λ := MF.Λ ⊕ MS.Λ ⊕ Ph q
    main := .inr (.inr .px)
    σ := MF.σ × MS.σ × Option Bool
    initialState := (MF.initialState, MS.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg MF MS q eFIn eFOut eSIn eSOut }

private def mk (MF MS : FinTM2) (i a fi wc wl n b t nt : List Bool)
    (SF : ∀ k, List (MF.Γ k)) (SS : ∀ k, List (MS.Γ k)) :
    ∀ k : Aux ⊕ MF.K ⊕ MS.K, List (G MF MS k)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .fInp => fi
  | .inl .wCopy => wc
  | .inl .wLen => wl
  | .inl .nStk => n
  | .inl .bud => b
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inr (.inl k) => SF k
  | .inr (.inr k) => SS k

@[simp] private lemma urF (MF MS : FinTM2) (i a fi wc wl n b t nt : List Bool)
    (SF : ∀ k, List (MF.Γ k)) (SS : ∀ k, List (MS.Γ k)) (k : MF.K) (v : List (MF.Γ k)) :
    update (mk MF MS i a fi wc wl n b t nt SF SS) (.inr (.inl k)) v =
      mk MF MS i a fi wc wl n b t nt (update SF k v) SS := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j | j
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
  · rfl

@[simp] private lemma urS (MF MS : FinTM2) (i a fi wc wl n b t nt : List Bool)
    (SF : ∀ k, List (MF.Γ k)) (SS : ∀ k, List (MS.Γ k)) (k : MS.K) (v : List (MS.Γ k)) :
    update (mk MF MS i a fi wc wl n b t nt SF SS) (.inr (.inr k)) v =
      mk MF MS i a fi wc wl n b t nt SF (update SS k v) := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j | j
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
  · by_cases h : j = k
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lCF (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (wc wl : List Bool) (c : MF.Cfg) : (N MF MS q eFIn eFOut eSIn eSOut).Cfg :=
  { l := match c.l with | some l => some (.inl l) | none => some (.inr (.inr .readF))
    var := (c.var, MS.initialState, none)
    stk := mk MF MS [] [] [] wc wl [] [] [] [] c.stk (fun _ => []) }

private def lCS (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (c : MS.Cfg) : (N MF MS q eFIn eFOut eSIn eSOut).Cfg :=
  { l := c.l.map (fun l => .inr (.inl l))
    var := (MF.initialState, c.var, none)
    stk := mk MF MS [] [] [] [] [] [] [] [] [] (fun _ => []) c.stk }

private lemma stepAux_lSF (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (wc wl : List Bool) (s : TM2.Stmt MF.Γ MF.Λ MF.σ) (v : MF.σ) (SF : ∀ k, List (MF.Γ k)) :
    TM2.stepAux (lSF MF MS q s) (v, MS.initialState, none)
        (mk MF MS [] [] [] wc wl [] [] [] [] SF (fun _ => [])) =
      lCF MF MS q eFIn eFOut eSIn eSOut wc wl (TM2.stepAux s v SF) := by
  induction s generalizing v SF with
  | push k f s ih =>
    simp only [lSF, TM2.stepAux, mk]; rw [urF]; exact ih v (update SF k (f v :: SF k))
  | peek k f s ih =>
    simp only [lSF, TM2.stepAux, mk]; exact ih (f v (SF k).head?) SF
  | pop k f s ih =>
    simp only [lSF, TM2.stepAux, mk]; rw [urF]; exact ih (f v (SF k).head?) (update SF k (SF k).tail)
  | load f s ih => simp only [lSF, TM2.stepAux]; exact ih (f v) SF
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [lSF, TM2.stepAux]; cases f v
    · exact ih₂ v SF
    · exact ih₁ v SF
  | goto f => simp [lSF, TM2.stepAux, lCF]; rfl
  | halt => simp [lSF, TM2.stepAux, lCF]; rfl

private lemma iter_lCF_active (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (wc wl : List Bool) :
    ∀ (steps : ℕ) (c : MF.Cfg) (out : List (MF.Γ MF.k₁)),
      (flip bind MF.step)^[steps] (some c) = some (haltList MF out) →
      ∃ m ≤ steps, (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[m]
          (some (lCF MF MS q eFIn eFOut eSIn eSOut wc wl c)) =
        some (lCF MF MS q eFIn eFOut eSIn eSOut wc wl (haltList MF out)) := by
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
      have hnone : flip bind MF.step (some ⟨none, var, stk⟩) = none := rfl
      rw [hnone] at h
      have hstuck : ∀ t, (flip bind MF.step)^[t] none = none := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply]; exact iht
      rw [hstuck] at h
      cases h
    · rw [Function.iterate_succ_apply] at h
      have hst : flip bind MF.step (some ⟨some l, var, stk⟩) =
          some (TM2.stepAux (MF.m l) var stk) := rfl
      rw [hst] at h
      obtain ⟨m, hm, hrun⟩ := ih (TM2.stepAux (MF.m l) var stk) out h
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstN : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
          (some (lCF MF MS q eFIn eFOut eSIn eSOut wc wl ⟨some l, var, stk⟩)) =
          some (lCF MF MS q eFIn eFOut eSIn eSOut wc wl (TM2.stepAux (MF.m l) var stk)) := by
        simp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lCF, N, prg]
        exact congrArg some (stepAux_lSF MF MS q eFIn eFOut eSIn eSOut wc wl (MF.m l) var stk)
      rw [hstN]; exact hrun

private lemma stepAux_lSS (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (s : TM2.Stmt MS.Γ MS.Λ MS.σ) (v : MS.σ) (SS : ∀ k, List (MS.Γ k)) :
    TM2.stepAux (lSS MF MS q s) (MF.initialState, v, none)
        (mk MF MS [] [] [] [] [] [] [] [] [] (fun _ => []) SS) =
      lCS MF MS q eFIn eFOut eSIn eSOut (TM2.stepAux s v SS) := by
  induction s generalizing v SS with
  | push k f s ih =>
    simp only [lSS, TM2.stepAux, mk]; rw [urS]; exact ih v (update SS k (f v :: SS k))
  | peek k f s ih =>
    simp only [lSS, TM2.stepAux, mk]; exact ih (f v (SS k).head?) SS
  | pop k f s ih =>
    simp only [lSS, TM2.stepAux, mk]; rw [urS]; exact ih (f v (SS k).head?) (update SS k (SS k).tail)
  | load f s ih => simp only [lSS, TM2.stepAux]; exact ih (f v) SS
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [lSS, TM2.stepAux]; cases f v
    · exact ih₂ v SS
    · exact ih₁ v SS
  | goto f => simp [lSS, TM2.stepAux, lCS]; rfl
  | halt => simp [lSS, TM2.stepAux, lCS]; rfl

private lemma iter_lCS (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (n : ℕ) (oc : Option MS.Cfg) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[n]
        (Option.map (lCS MF MS q eFIn eFOut eSIn eSOut) oc) =
      Option.map (lCS MF MS q eFIn eFOut eSIn eSOut) ((flip bind MS.step)^[n] oc) := by
  induction n generalizing oc with
  | zero => rfl
  | succ n ih =>
    cases oc with
    | none => exact ih none
    | some c =>
      change (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[n]
        ((N MF MS q eFIn eFOut eSIn eSOut).step (lCS MF MS q eFIn eFOut eSIn eSOut c)) =
        Option.map (lCS MF MS q eFIn eFOut eSIn eSOut) ((flip bind MS.step)^[n] (MS.step c))
      have hst : (N MF MS q eFIn eFOut eSIn eSOut).step (lCS MF MS q eFIn eFOut eSIn eSOut c) =
          Option.map (lCS MF MS q eFIn eFOut eSIn eSOut) (MS.step c) := by
        rcases c with ⟨_ | l, var, stk⟩
        · rfl
        · simp only [FinTM2.step, TM2.step, lCS, Option.map_some, N, prg]
          exact congrArg some (stepAux_lSS MF MS q eFIn eFOut eSIn eSOut (MS.m l) var stk)
      rw [hst]; exact ih (MS.step c)

private lemma stepAux_pushMany_bud (MF MS : FinTM2) (q : Polynomial ℕ)
    (m : ℕ) (s : TM2.Stmt (G MF MS) (MF.Λ ⊕ MS.Λ ⊕ Ph q) (MF.σ × MS.σ × Option Bool))
    (v : MF.σ × MS.σ × Option Bool) (a wc wl n b : List Bool) :
    TM2.stepAux (pushMany MF MS q .bud m s) v
        (mk MF MS [] a [] wc wl n b [] [] (fun _ => []) (fun _ => [])) =
      TM2.stepAux s v
        (mk MF MS [] a [] wc wl n (List.replicate m true ++ b) [] []
          (fun _ => []) (fun _ => [])) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hupd : update (mk MF MS [] a [] wc wl n b [] [] (fun _ => []) (fun _ => []))
        (.inl .bud) (true :: b) =
        mk MF MS [] a [] wc wl n (true :: b) [] [] (fun _ => []) (fun _ => []) := by
      funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [hupd, ih (true :: b)]
    congr 1
    funext j; rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (x rest fi : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[x.length + 1]
      (some { l := some (.inr (.inr .px)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS (delimit (bitEncode x) ++ rest) [] fi [] [] [] [] [] []
                (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .pw)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS rest [] ((bitEncode x).reverse ++ fi) [] [] [] [] [] []
               (fun _ => []) (fun _ => []) } := by
  induction x generalizing fi with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    simp only [hbe0, delimit, List.singleton_append, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .px)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS (delimit (bitEncode (b :: xs)) ++ rest) [] fi [] [] [] [] [] []
                  (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .px)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS (delimit (bitEncode xs) ++ rest) []
                 (false :: b :: true :: fi) [] [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, hbe, List.append_assoc]

private lemma run_pw (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (w fi wc wl : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[w.length + 1]
      (some { l := some (.inr (.inr .pw)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS (bitEncode w) [] fi wc wl [] [] [] [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .mvF)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] [] fi ((bitEncode w).reverse ++ wc)
               (List.replicate w.length true ++ wl) [] [] [] [] (fun _ => []) (fun _ => []) } := by
  induction w generalizing wc wl with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond, List.reverse_nil,
      List.nil_append, List.length_nil, List.replicate_zero]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons b ws ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: ws) = true :: b :: false :: bitEncode ws := rfl
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .pw)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS (bitEncode (b :: ws)) [] fi wc wl [] [] [] []
                  (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .pw)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS (bitEncode ws) [] fi (false :: b :: true :: wc) (true :: wl)
                 [] [] [] [] (fun _ => []) (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, hbe, List.replicate_succ', List.append_assoc]

private lemma run_mvF (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (fi wc wl : List Bool) (t : List (MF.Γ MF.k₀)) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[fi.length + 1]
      (some { l := some (.inr (.inr .mvF)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] [] fi wc wl [] [] [] [] (update (fun _ => []) MF.k₀ t)
                (fun _ => []) }) =
      some { l := some (.inl MF.main), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] [] [] wc wl [] [] [] []
               (update (fun _ => []) MF.k₀ (fi.reverse.map eFIn.symm ++ t)) (fun _ => []) } := by
  induction fi generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .mvF)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] [] (c :: cs) wc wl [] [] [] [] (update (fun _ => []) MF.k₀ t)
                  (fun _ => []) }) =
        some { l := some (.inr (.inr .mvF)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] [] cs wc wl [] [] [] []
                 (update (fun _ => []) MF.k₀ (eFIn.symm c :: t)) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j | _
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hj : j = MF.k₀
        · subst hj; simp [mk, update]
        · simp [mk, update, hj]
      · simp [mk, update]
    rw [h1, ih]; simp

private lemma run_readF (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (y a wc wl nS : List Bool) (vF : MF.σ) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[y.length + 1]
      (some { l := some (.inr (.inr .readF)), var := (vF, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl nS [] [] []
                (update (fun _ => []) MF.k₁ ((bitEncode y).map eFOut.symm)) (fun _ => []) }) =
      some { l := some (.inr (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩))),
             var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] ((delimit (bitEncode y)).reverse ++ a) [] wc wl
               (List.replicate y.length true ++ nS) [] [] [] (fun _ => []) (fun _ => []) } := by
  induction y generalizing a nS with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hupd : update (fun _ => []) MF.k₁ ((bitEncode ([] : List Bool)).map eFOut.symm) =
        fun _ => [] := by
      funext j; by_cases h : j = MF.k₁
      · subst h; simp [hbe0, update]
      · simp [update, h]
    rw [hupd]
    simp only [hbe0, delimit, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add, List.replicate_zero, List.singleton_append]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.map_none, beq_iff_eq, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j | _
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hj : j = MF.k₁
      · subst hj; simp [mk, update]
      · simp [mk, update, hj]
    · simp [mk, update]
  | cons b ys ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: ys) = true :: b :: false :: bitEncode ys := rfl
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .readF)), var := (vF, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl nS [] [] []
                  (update (fun _ => []) MF.k₁ ((bitEncode (b :: ys)).map eFOut.symm))
                  (fun _ => []) }) =
        some { l := some (.inr (.inr .readF)), var := (vF, MS.initialState, none),
               stk := mk MF MS [] (false :: true :: b :: true :: true :: true :: a) [] wc wl
                 (true :: nS) [] [] []
                 (update (fun _ => []) MF.k₁ ((bitEncode ys).map eFOut.symm)) (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Equiv.apply_symm_apply, Option.getD_some, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | j | _
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hj : j = MF.k₁
        · subst hj; simp [mk, update]
        · simp [mk, update, hj]
      · simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, hbe, delimit, List.replicate_succ', List.append_assoc]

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

private lemma run_hMulRest (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a wc wl b t : List Bool) (c r : ℕ) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[c + 1]
      (some { l := some (.inr (.inr (.hMulRest j))),
              var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl (List.replicate r true) b t (List.replicate c true)
                (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr (.hMulOuter j))),
             var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc wl (List.replicate (c + r) true) b t []
               (fun _ => []) (fun _ => []) } := by
  induction c generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr (.hMulRest j))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (List.replicate r true) b t (List.replicate (c + 1) true)
                  (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr (.hMulRest j))),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl (List.replicate (r + 1) true) b t (List.replicate c true)
                 (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopy (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a wc wl t : List Bool) (c b nt : ℕ) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[c + 1]
      (some { l := some (.inr (.inr (.hMulCopy j))),
              var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl (List.replicate c true) (List.replicate b true) t
                (List.replicate nt true) (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr (.hMulRest j))),
             var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc wl [] (List.replicate (c + b) true) t
               (List.replicate (c + nt) true) (fun _ => []) (fun _ => []) } := by
  induction c generalizing b nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr (.hMulCopy j))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (List.replicate (c + 1) true) (List.replicate b true)
                  t (List.replicate nt true) (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr (.hMulCopy j))),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl (List.replicate c true) (List.replicate (b + 1) true)
                 t (List.replicate (nt + 1) true) (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuter (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a wc wl : List Bool) (n m b : ℕ) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.inr (.hMulOuter j))),
              var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl (List.replicate n true) (List.replicate b true)
                (List.replicate m true) [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))),
             var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc wl (List.replicate n true) (List.replicate (m * n + b) true)
               [] [] (fun _ => []) (fun _ => []) } := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr (.hMulOuter j))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (List.replicate n true) (List.replicate b true)
                  (List.replicate (m + 1) true) [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr (.hMulCopy j))),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl (List.replicate n true) (List.replicate b true)
                 (List.replicate m true) [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    have h2 := run_hMulCopy MF MS q eFIn eFOut eSIn eSOut j a wc wl (List.replicate m true) n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRest MF MS q eFIn eFOut eSIn eSOut j a wc wl (List.replicate (n + b) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulMove (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (j : Fin q.natDegree) (a wc wl n : List Bool) (c t : ℕ) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[c + 1]
      (some { l := some (.inr (.inr (.hMulMove j))),
              var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl n (List.replicate c true) (List.replicate t true) []
                (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr (.hMulOuter j))),
             var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc wl n [] (List.replicate (c + t) true) []
               (fun _ => []) (fun _ => []) } := by
  induction c generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr (.hMulMove j))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl n (List.replicate (c + 1) true) (List.replicate t true)
                  [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr (.hMulMove j))),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl n (List.replicate c true) (List.replicate (t + 1) true)
                 [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_horner_from (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc wl : List Bool) (n rem : ℕ) (hrem : rem ≤ q.natDegree) :
    ∃ steps ≤ rem * (q.eval (n + 1) * (2 * n + 4) + 3) + 1,
      (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[steps]
        (some { l := some (.inr (.inr (.hAdd ⟨q.natDegree - rem, by omega⟩))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (List.replicate n true)
                  (List.replicate (horner q n (q.natDegree - rem) * n) true) [] []
                  (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .drainN)),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl (List.replicate n true)
                 (List.replicate (q.eval n) true) [] [] (fun _ => []) (fun _ => []) } := by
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
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
      simp [mk, hcoeff]
  | succ r ih =>
    set idx := q.natDegree - (r + 1) with hidx
    have hlt : idx < q.natDegree := by omega
    have hnext : idx + 1 = q.natDegree - r := by omega
    have hadd_val : q.coeff (q.natDegree - idx) + horner q n idx * n = horner q n (idx + 1) := by
      rw [horner, Nat.add_comm]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr (.hAdd ⟨idx, by omega⟩))),
                var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (List.replicate n true)
                  (List.replicate (horner q n idx * n) true) [] []
                  (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr (.hMulMove ⟨idx, hlt⟩))),
               var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl (List.replicate n true)
                 (List.replicate (horner q n (idx + 1)) true) [] []
                 (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind]
      simp only [FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_bud]
      simp only [hlt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
        simp [mk, hadd_val]
    have h2 := run_hMulMove MF MS q eFIn eFOut eSIn eSOut ⟨idx, hlt⟩ a wc wl
      (List.replicate n true) (horner q n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter MF MS q eFIn eFOut eSIn eSOut ⟨idx, hlt⟩ a wc wl n
      (horner q n (idx + 1)) 0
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

private lemma run_drainN (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc wl n b : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[n.length + 1]
      (some { l := some (.inr (.inr .drainN)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl n b [] [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc wl [] b [] [] (fun _ => []) (fun _ => []) } := by
  induction n with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .drainN)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc wl (c :: cs) b [] [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .drainN)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc wl cs b [] [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_cmp_le (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc : List Bool) (m B : ℕ) (h : m ≤ B) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[m + 1]
      (some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc (List.replicate m true) [] (List.replicate B true) [] []
                (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .okDrainBud)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc [] [] (List.replicate (B - m) true) [] []
               (fun _ => []) (fun _ => []) } := by
  induction m generalizing B with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ m ih =>
    cases B with
    | zero => omega
    | succ B =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
          (some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
                  stk := mk MF MS [] a [] wc (List.replicate (m + 1) true) []
                    (List.replicate (B + 1) true) [] [] (fun _ => []) (fun _ => []) }) =
          some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
                 stk := mk MF MS [] a [] wc (List.replicate m true) [] (List.replicate B true)
                   [] [] (fun _ => []) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
      rw [h1, ih B (by omega)]; simp

private lemma run_cmp_gt (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc : List Bool) (m B : ℕ) (h : B < m) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[B + 1]
      (some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc (List.replicate m true) [] (List.replicate B true) [] []
                (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .failW)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc (List.replicate (m - B - 1) true) [] [] [] []
               (fun _ => []) (fun _ => []) } := by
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
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | succ B ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
          (some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
                  stk := mk MF MS [] a [] wc (List.replicate (m + 1) true) []
                    (List.replicate (B + 1) true) [] [] (fun _ => []) (fun _ => []) }) =
          some { l := some (.inr (.inr .cmp)), var := (MF.initialState, MS.initialState, none),
                 stk := mk MF MS [] a [] wc (List.replicate m true) [] (List.replicate B true)
                   [] [] (fun _ => []) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
      rw [h1, ih m (by omega)]; simp

private lemma run_okDrainBud (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc b : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[b.length + 1]
      (some { l := some (.inr (.inr .okDrainBud)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc [] [] b [] [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .revW)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
  induction b with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .okDrainBud)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc [] [] (c :: cs) [] [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .okDrainBud)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc [] [] cs [] [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_revW (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a wc t : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[wc.length + 1]
      (some { l := some (.inr (.inr .revW)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc [] [] [] t [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .appW)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] [] [] [] [] (wc.reverse ++ t) [] (fun _ => []) (fun _ => []) } := by
  induction wc generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .revW)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] (c :: cs) [] [] [] t [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .revW)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] cs [] [] [] (c :: t) [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, List.append_assoc]

private lemma run_appW (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a t : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[t.length + 1]
      (some { l := some (.inr (.inr .appW)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] [] [] [] [] t [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .mvS)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] (t.reverse ++ a) [] [] [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
  induction t generalizing a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .appW)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] [] [] [] [] (c :: cs) [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .appW)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] (c :: a) [] [] [] [] [] cs [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, List.append_assoc]

private lemma run_mvS (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool)
    (a : List Bool) (t : List (MS.Γ MS.k₀)) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[a.length + 1]
      (some { l := some (.inr (.inr .mvS)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] [] [] [] [] [] [] (fun _ => [])
                (update (fun _ => []) MS.k₀ t) }) =
      some { l := some (.inr (.inl MS.main)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] [] [] [] [] [] [] [] [] (fun _ => [])
               (update (fun _ => []) MS.k₀ (a.reverse.map eSIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .mvS)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] (c :: cs) [] [] [] [] [] [] [] (fun _ => [])
                  (update (fun _ => []) MS.k₀ t) }) =
        some { l := some (.inr (.inr .mvS)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] cs [] [] [] [] [] [] [] (fun _ => [])
                 (update (fun _ => []) MS.k₀ (eSIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | s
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
      · by_cases hs : s = MS.k₀
        · subst hs; simp [mk, update]
        · simp [mk, update, hs]
    rw [h1, ih]; simp

private lemma run_failAcc (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (a : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[a.length + 1]
      (some { l := some (.inr (.inr .failAcc)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] [] [] [] [] [] [] (fun _ => []) (fun _ => []) }) =
      some (haltList (N MF MS q eFIn eFOut eSIn eSOut) [eSOut.symm false]) := by
  induction a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | s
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
    · by_cases hs : s = MS.k₁
      · subst hs; simp [mk, update]; try rfl
      · simp [mk, update, hs]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .failAcc)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] (c :: cs) [] [] [] [] [] [] [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .failAcc)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] cs [] [] [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_failWC (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (a wc : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[wc.length + 1]
      (some { l := some (.inr (.inr .failWC)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc [] [] [] [] [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .failAcc)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] [] [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
  induction wc with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .failWC)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] (c :: cs) [] [] [] [] [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .failWC)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] cs [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_failW (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (a wc wl : List Bool) :
    (flip bind (N MF MS q eFIn eFOut eSIn eSOut).step)^[wl.length + 1]
      (some { l := some (.inr (.inr .failW)), var := (MF.initialState, MS.initialState, none),
              stk := mk MF MS [] a [] wc wl [] [] [] [] (fun _ => []) (fun _ => []) }) =
      some { l := some (.inr (.inr .failWC)), var := (MF.initialState, MS.initialState, none),
             stk := mk MF MS [] a [] wc [] [] [] [] [] (fun _ => []) (fun _ => []) } := by
  induction wl with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N MF MS q eFIn eFOut eSIn eSOut).step
        (some { l := some (.inr (.inr .failW)), var := (MF.initialState, MS.initialState, none),
                stk := mk MF MS [] a [] wc (c :: cs) [] [] [] [] (fun _ => []) (fun _ => []) }) =
        some { l := some (.inr (.inr .failW)), var := (MF.initialState, MS.initialState, none),
               stk := mk MF MS [] a [] wc cs [] [] [] [] (fun _ => []) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma lCF_initList (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (wc wl l : List Bool) :
    ({ l := some (.inl MF.main), var := (MF.initialState, MS.initialState, none),
       stk := mk MF MS [] [] [] wc wl [] [] [] [] (update (fun _ => []) MF.k₀ (l.map eFIn.symm))
         (fun _ => []) } : (N MF MS q eFIn eFOut eSIn eSOut).Cfg) =
      lCF MF MS q eFIn eFOut eSIn eSOut wc wl (initList MF (l.map eFIn.invFun)) := by
  simp only [initList, lCF]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s | _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : s = MF.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]
  · rfl

private lemma lCF_haltList (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (wc wl l : List Bool) :
    lCF MF MS q eFIn eFOut eSIn eSOut wc wl (haltList MF (l.map eFOut.invFun)) =
      { l := some (.inr (.inr .readF)), var := (MF.initialState, MS.initialState, none),
        stk := mk MF MS [] [] [] wc wl [] [] [] []
          (update (fun _ => []) MF.k₁ (l.map eFOut.symm)) (fun _ => []) } := by
  simp only [haltList, lCF]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | s | _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : s = MF.k₁
    · subst h; simp [mk, update]; try rfl
    · simp [mk, update, h]
  · rfl

private lemma lCS_initList (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (l : List Bool) :
    ({ l := some (.inr (.inl MS.main)), var := (MF.initialState, MS.initialState, none),
       stk := mk MF MS [] [] [] [] [] [] [] [] [] (fun _ => [])
         (update (fun _ => []) MS.k₀ (l.map eSIn.symm)) } : (N MF MS q eFIn eFOut eSIn eSOut).Cfg) =
      lCS MF MS q eFIn eFOut eSIn eSOut (initList MS (l.map eSIn.invFun)) := by
  simp only [initList, lCS]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | s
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
  · by_cases h : s = MS.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma lCS_haltList (MF MS : FinTM2) (q : Polynomial ℕ)
    (eFIn : MF.Γ MF.k₀ ≃ Bool) (eFOut : MF.Γ MF.k₁ ≃ Bool)
    (eSIn : MS.Γ MS.k₀ ≃ Bool) (eSOut : MS.Γ MS.k₁ ≃ Bool) (out : List (MS.Γ MS.k₁)) :
    lCS MF MS q eFIn eFOut eSIn eSOut (haltList MS out) =
      haltList (N MF MS q eFIn eFOut eSIn eSOut) out := by
  simp only [haltList, lCS, N, Option.map_none]
  congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | s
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
  · by_cases h : s = MS.k₁
    · subst h; simp [mk]; try rfl
    · simp [mk, h]

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp [ih]; omega

private lemma poly_eval_deg_le (q : Polynomial ℕ) (m : ℕ) :
    q.eval m ≤ q.eval 1 * (m ^ q.natDegree + 1) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (OMA.R_ComplexityTheory_NP_ne_coNP_R10.pow_le_pow_succ m i q.natDegree
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma add_one_pow_le (n k : ℕ) : (n + 1) ^ k ≤ 2 ^ k * (n ^ k + 1) := by
  rcases n with _ | n
  · simp only [Nat.zero_add, one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
  · have h1 : n + 1 + 1 ≤ 2 * (n + 1) := by omega
    calc (n + 1 + 1) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ k * (n + 1) ^ k := mul_pow 2 (n + 1) k
      _ ≤ 2 ^ k * ((n + 1) ^ k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

private lemma mul_add_pow_le (c n k : ℕ) :
    (c * (n + 1)) ^ k ≤ (2 * c) ^ k * (n ^ k + 1) := by
  calc (c * (n + 1)) ^ k = c ^ k * (n + 1) ^ k := mul_pow c (n + 1) k
    _ ≤ c ^ k * (2 ^ k * (n ^ k + 1)) := Nat.mul_le_mul_left _ (add_one_pow_le n k)
    _ = (2 * c) ^ k * (n ^ k + 1) := by rw [mul_pow]; ring

end OMA.NPneCoNPR10H3

open OMA.NPneCoNPR10H3 in
theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R10.H3 := by
  intro S f q a b k hdeg ⟨MS, hMS⟩ ⟨MF, hMF⟩ hflen
  have hk1 : 1 ≤ k := by omega
  let B : ℕ := 2 * b + 3
  let C : ℕ :=
    (q.natDegree + 1) * (8 * q.eval 1 * (2 * (b + 1)) ^ k + 8 * q.eval 1 + 4) +
    a * ((2 * B) ^ k + 1) + 12 * b + 40
  refine ⟨C, {
    tm := N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet MS.inputAlphabet MS.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := MS.outputAlphabet
    time := fun n => C * (n ^ k + 1)
    outputsFun := fun xw => ?_
  }, fun _ => le_rfl⟩
  rcases xw with ⟨x, w⟩
  change TM2OutputsInTime
    (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet MS.inputAlphabet MS.outputAlphabet)
    (List.map id (delimit (bitEncode x) ++ bitEncode w))
    (some (List.map MS.outputAlphabet.invFun
      [decide (w.length ≤ q.eval (f x).length) && S (f x, w)]))
    (C * ((delimit (bitEncode x) ++ bitEncode w).length ^ k + 1))
  erw [List.map_id]
  suffices hEx : ∃ n ≤ C * ((delimit (bitEncode x) ++ bitEncode w).length ^ k + 1),
      (flip bind (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
        MS.inputAlphabet MS.outputAlphabet).step)^[n]
        (some (initList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode w))) =
      some (haltList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
        MS.inputAlphabet MS.outputAlphabet)
        (List.map MS.outputAlphabet.invFun
          [decide (w.length ≤ q.eval (f x).length) && S (f x, w)])) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet) (delimit (bitEncode x) ++ bitEncode w) =
      { l := some (.inr (.inr .px)), var := (MF.tm.initialState, MS.tm.initialState, none),
        stk := mk MF.tm MS.tm (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] [] [] []
          (fun _ => []) (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> rfl
  have h1 := run_px MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet x (bitEncode w) []
  simp only [List.append_nil] at h1
  have h2 := run_pw MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet w (bitEncode x).reverse [] []
  simp only [List.append_nil] at h2
  have h3 := run_mvF MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet (bitEncode x).reverse (bitEncode w).reverse
    (List.replicate w.length true) []
  have hupdF : update (fun _ => []) MF.tm.k₀ ([] : List (MF.tm.Γ MF.tm.k₀)) = fun _ => [] := by
    funext j; by_cases h : j = MF.tm.k₀
    · subst h; simp [update]
    · simp [update, h]
  rw [hupdF, List.reverse_reverse, List.append_nil, lCF_initList] at h3
  obtain ⟨⟨stepsF, hstepsF⟩, hstepsF_le⟩ := MF.outputsFun x
  obtain ⟨mF, hmF_le, h4⟩ := iter_lCF_active MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet (bitEncode w).reverse (List.replicate w.length true)
    stepsF (initList MF.tm (List.map MF.inputAlphabet.invFun (bitEncode x)))
    (List.map MF.outputAlphabet.invFun (bitEncode (f x))) hstepsF
  rw [lCF_haltList] at h4
  have h5 := run_readF MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet (f x) [] (bitEncode w).reverse
    (List.replicate w.length true) [] MF.tm.initialState
  simp only [List.append_nil] at h5
  obtain ⟨stH, hstH, h6⟩ := run_horner_from MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
    (bitEncode w).reverse (List.replicate w.length true) (f x).length q.natDegree le_rfl
  simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at h6
  have h7 := run_drainN MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
    MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
    (bitEncode w).reverse (List.replicate w.length true)
    (List.replicate (f x).length true) (List.replicate (q.eval (f x).length) true)
  simp only [List.length_replicate] at h7
  set L := (delimit (bitEncode x) ++ bitEncode w).length with hLdef
  have hL : L = 6 * x.length + 1 + 3 * w.length := by
    simp only [hLdef, List.length_append, length_delimit, len_bitEncode_list]; omega
  have hfx_enc : (bitEncode (f x)).length ≤ b * (L + 1) := by
    have h := hflen x
    have hx : ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length =
        3 * x.length := OMA.R_ComplexityTheory_NP_ne_coNP_R10.encode_length x
    have hfx : ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode (f x)).length =
        (bitEncode (f x)).length := rfl
    rw [hfx, hx] at h
    exact le_trans h (Nat.mul_le_mul_left b (by omega))
  have hfx_len : (f x).length ≤ b * (L + 1) := by
    have := len_bitEncode_list (f x); omega
  have hL_le_pow : L ≤ L ^ k + 1 := by
    have := OMA.R_ComplexityTheory_NP_ne_coNP_R10.pow_le_pow_succ L 1 k hk1
    simpa using this
  have hfx_succ : (f x).length + 1 ≤ (b + 1) * (L + 1) := by
    have : (b + 1) * (L + 1) = b * (L + 1) + (L + 1) := by ring
    omega
  have hq_succ_mul : q.eval ((f x).length + 1) * (2 * (f x).length + 4) ≤
      8 * q.eval 1 * (2 * (b + 1)) ^ k * (L ^ k + 1) + 8 * q.eval 1 := by
    set m := (f x).length
    have hq1 : q.eval (m + 1) ≤ q.eval 1 * ((m + 1) ^ q.natDegree + 1) :=
      poly_eval_deg_le q (m + 1)
    have h2 : (m + 1) ^ q.natDegree + 1 ≤ 2 * (m + 1) ^ q.natDegree := by
      have : 1 ≤ (m + 1) ^ q.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega
    have h3 : 2 * m + 4 ≤ 4 * (m + 1) := by omega
    have h4 : q.eval (m + 1) * (2 * m + 4) ≤ 8 * q.eval 1 * (m + 1) ^ (q.natDegree + 1) := by
      calc q.eval (m + 1) * (2 * m + 4)
          ≤ (q.eval 1 * (2 * (m + 1) ^ q.natDegree)) * (4 * (m + 1)) :=
            Nat.mul_le_mul (le_trans hq1 (Nat.mul_le_mul_left _ h2)) h3
        _ = 8 * q.eval 1 * ((m + 1) ^ q.natDegree * (m + 1)) := by ring
        _ = 8 * q.eval 1 * (m + 1) ^ (q.natDegree + 1) := by rw [pow_succ]
    have h5 : (m + 1) ^ (q.natDegree + 1) ≤ (m + 1) ^ k + 1 :=
      OMA.R_ComplexityTheory_NP_ne_coNP_R10.pow_le_pow_succ (m + 1) (q.natDegree + 1) k (by omega)
    have h6 : (m + 1) ^ k ≤ (2 * (b + 1)) ^ k * (L ^ k + 1) :=
      le_trans (Nat.pow_le_pow_left hfx_succ k) (mul_add_pow_le (b + 1) L k)
    calc q.eval (m + 1) * (2 * m + 4)
        ≤ 8 * q.eval 1 * ((2 * (b + 1)) ^ k * (L ^ k + 1) + 1) :=
          le_trans h4 (Nat.mul_le_mul_left _ (by omega))
      _ = 8 * q.eval 1 * (2 * (b + 1)) ^ k * (L ^ k + 1) + 8 * q.eval 1 := by ring
  have hq_le : q.eval (f x).length ≤
      8 * q.eval 1 * (2 * (b + 1)) ^ k * (L ^ k + 1) + 8 * q.eval 1 := by
    have hmono : q.eval (f x).length ≤ q.eval ((f x).length + 1) :=
      OMA.R_ComplexityTheory_NP_ne_coNP_R10.eval_mono q (Nat.le_succ _)
    have hmul : q.eval ((f x).length + 1) ≤ q.eval ((f x).length + 1) * (2 * (f x).length + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hstH_bound : stH + q.eval (f x).length ≤
      (q.natDegree + 1) * (8 * q.eval 1 * (2 * (b + 1)) ^ k + 8 * q.eval 1 + 4) * (L ^ k + 1) := by
    set K := 8 * q.eval 1 * (2 * (b + 1)) ^ k + 8 * q.eval 1 + 4
    have hK : K * (L ^ k + 1) =
        8 * q.eval 1 * (2 * (b + 1)) ^ k * (L ^ k + 1) + (8 * q.eval 1 + 4) * (L ^ k + 1) := by
      ring
    have h8 : 8 * q.eval 1 + 4 ≤ (8 * q.eval 1 + 4) * (L ^ k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h1 : q.eval ((f x).length + 1) * (2 * (f x).length + 4) + 3 ≤ K * (L ^ k + 1) := by
      omega
    have h2 : q.natDegree * (q.eval ((f x).length + 1) * (2 * (f x).length + 4) + 3) ≤
        q.natDegree * (K * (L ^ k + 1)) := Nat.mul_le_mul_left _ h1
    have h3 : q.eval (f x).length + 1 ≤ K * (L ^ k + 1) := by
      have hm1 : q.eval (f x).length ≤ q.eval ((f x).length + 1) :=
        OMA.R_ComplexityTheory_NP_ne_coNP_R10.eval_mono q (Nat.le_succ _)
      have hm2 : q.eval ((f x).length + 1) ≤ q.eval ((f x).length + 1) * (2 * (f x).length + 4) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans (by omega) h1
    have h4 : (q.natDegree + 1) * K * (L ^ k + 1) =
        q.natDegree * (K * (L ^ k + 1)) + K * (L ^ k + 1) := by ring
    have h5 : stH + q.eval (f x).length ≤
        q.natDegree * (K * (L ^ k + 1)) + (q.eval (f x).length + 1) := by omega
    exact le_trans h5 (by rw [h4]; exact Nat.add_le_add_left h3 _)
  have hmF_bound : mF ≤ b * (L ^ k + 1) := by
    have hstepsF_le' : stepsF ≤ MF.time (bitEncode x).length := hstepsF_le
    have h1 : stepsF ≤ b * ((bitEncode x).length + 1) :=
      le_trans hstepsF_le' (hMF (bitEncode x).length)
    have h2 : (bitEncode x).length + 1 ≤ L ^ k + 1 := by
      rw [len_bitEncode_list]; omega
    exact le_trans hmF_le (le_trans h1 (Nat.mul_le_mul_left b h2))
  have hdel_fx : (delimit (bitEncode (f x))).length ≤ 2 * b * (L + 1) + 1 := by
    rw [length_delimit, Nat.mul_assoc]; omega
  by_cases hwle : w.length ≤ q.eval (f x).length
  · have h8 := run_cmp_le MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse w.length (q.eval (f x).length) hwle
    have h9 := run_okDrainBud MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse (List.replicate (q.eval (f x).length - w.length) true)
    simp only [List.length_replicate] at h9
    have h10 := run_revW MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse []
    simp only [List.reverse_reverse, List.append_nil] at h10
    have h11 := run_appW MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse (bitEncode w)
    set encS := delimit (bitEncode (f x)) ++ bitEncode w with hencS
    have haccS : (bitEncode w).reverse ++ (delimit (bitEncode (f x))).reverse = encS.reverse := by
      rw [hencS, List.reverse_append]
    rw [haccS] at h11
    have h12 := run_mvS MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet encS.reverse []
    have hupdS : update (fun _ => []) MS.tm.k₀ ([] : List (MS.tm.Γ MS.tm.k₀)) = fun _ => [] := by
      funext j; by_cases h : j = MS.tm.k₀
      · subst h; simp [update]
      · simp [update, h]
    rw [hupdS, List.reverse_reverse, List.append_nil, lCS_initList] at h12
    obtain ⟨⟨stepsS, hstepsS⟩, hstepsS_le⟩ := MS.outputsFun (f x, w)
    have h13 := iter_lCS MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet stepsS
      (some (initList MS.tm (List.map MS.inputAlphabet.invFun encS)))
    have hrun : (flip bind (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
        MS.inputAlphabet MS.outputAlphabet).step)^[
        stepsS + (encS.reverse.length + 1) + ((bitEncode w).length + 1) +
        ((bitEncode w).reverse.length + 1) + (q.eval (f x).length - w.length + 1) +
        (w.length + 1) + ((f x).length + 1) + stH + ((f x).length + 1) + mF +
        ((bitEncode x).reverse.length + 1) + (w.length + 1) + (x.length + 1)]
        (some (initList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet) (delimit (bitEncode x) ++ bitEncode w))) =
        some (haltList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet)
          (List.map MS.outputAlphabet.invFun
            [decide (w.length ≤ q.eval (f x).length) && S (f x, w)])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
        Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
        Function.iterate_add_apply, h7, Function.iterate_add_apply, h8,
        Function.iterate_add_apply, h9, Function.iterate_add_apply, h10,
        Function.iterate_add_apply, h11, Function.iterate_add_apply, h12]
      change (flip bind (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet).step)^[stepsS]
        (Option.map (lCS MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet) (some _)) = _
      have hout : List.map MS.outputAlphabet.invFun
          [decide (w.length ≤ q.eval (f x).length) && S (f x, w)] =
          List.map MS.outputAlphabet.invFun [S (f x, w)] := by
        simp only [hwle, decide_true, Bool.true_and]
      exact h13.trans
        ((congrArg (Option.map (lCS MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
            MS.inputAlphabet MS.outputAlphabet)) hstepsS).trans
          ((congrArg some (lCS_haltList MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
              MS.inputAlphabet MS.outputAlphabet _)).trans
            (congrArg (fun u => some (haltList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
                MS.inputAlphabet MS.outputAlphabet) u)) hout.symm)))
    refine ⟨_, ?_, hrun⟩
    have hencS_len : encS.length ≤ B * (L + 1) := by
      have hlen : encS.length = (delimit (bitEncode (f x))).length + (bitEncode w).length :=
        List.length_append
      have hw : (bitEncode w).length = 3 * w.length := len_bitEncode_list w
      have hB : B * (L + 1) = 2 * b * (L + 1) + 3 * (L + 1) := by ring
      omega
    have hstepsS_bound : stepsS ≤ a * ((2 * B) ^ k + 1) * (L ^ k + 1) := by
      have hstepsS_le' : stepsS ≤ MS.time encS.length := hstepsS_le
      have h1 : stepsS ≤ a * (encS.length ^ k + 1) :=
        le_trans hstepsS_le' (hMS encS.length)
      have h2 : encS.length ^ k ≤ (2 * B) ^ k * (L ^ k + 1) :=
        le_trans (Nat.pow_le_pow_left hencS_len k) (mul_add_pow_le B L k)
      calc stepsS ≤ a * ((2 * B) ^ k * (L ^ k + 1) + (L ^ k + 1)) :=
            le_trans h1 (Nat.mul_le_mul_left a (by omega))
        _ = a * ((2 * B) ^ k + 1) * (L ^ k + 1) := by ring
    have hlin : (encS.length + 1) + ((bitEncode w).length + 1) + ((bitEncode w).length + 1) +
        1 + 1 + ((f x).length + 1) + ((f x).length + 1) + mF + ((bitEncode x).length + 1) +
        (w.length + 1) + (x.length + 1) ≤ (12 * b + 40) * (L ^ k + 1) := by
      have hbw : (bitEncode w).length = 3 * w.length := len_bitEncode_list w
      have hbx : (bitEncode x).length = 3 * x.length := len_bitEncode_list x
      have hB : B * (L + 1) = 2 * b * (L + 1) + 3 * (L + 1) := by ring
      have hmul : (12 * b + 40) * (L ^ k + 1) =
          12 * b * (L ^ k + 1) + 40 * (L ^ k + 1) := by ring
      have hbl : b * (L + 1) ≤ b * (L ^ k + 2) := Nat.mul_le_mul_left b (by omega)
      have hbl2 : b * (L ^ k + 2) ≤ 2 * b * (L ^ k + 1) := by
        have : 2 * b * (L ^ k + 1) = b * (L ^ k + 1) + b * (L ^ k + 1) := by ring
        have : b ≤ b * (L ^ k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have : b * (L ^ k + 2) = b * (L ^ k + 1) + b := by ring
        omega
      have h12b : 12 * b * (L ^ k + 1) =
          4 * b * (L ^ k + 1) + 4 * b * (L ^ k + 1) + 4 * b * (L ^ k + 1) := by ring
      have h4b : 4 * b * (L ^ k + 1) = 2 * b * (L ^ k + 1) + 2 * b * (L ^ k + 1) := by ring
      have h2b : 2 * b * (L ^ k + 1) = b * (L ^ k + 1) + b * (L ^ k + 1) := by ring
      have h2bl : 2 * b * (L + 1) = b * (L + 1) + b * (L + 1) := by ring
      have : encS.length ≤ 2 * b * (L + 1) + 3 * (L + 1) := by omega
      have : 2 * b * (L + 1) ≤ 4 * b * (L ^ k + 1) := by omega
      omega
    have hCmul : C * (L ^ k + 1) =
        (q.natDegree + 1) * (8 * q.eval 1 * (2 * (b + 1)) ^ k + 8 * q.eval 1 + 4) * (L ^ k + 1) +
        a * ((2 * B) ^ k + 1) * (L ^ k + 1) + (12 * b + 40) * (L ^ k + 1) := by
      simp only [C]; ring
    simp only [List.length_reverse]
    omega
  · have hwgt : q.eval (f x).length < w.length := Nat.lt_of_not_ge hwle
    have h8 := run_cmp_gt MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse w.length (q.eval (f x).length) hwgt
    have h9 := run_failW MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse (List.replicate (w.length - q.eval (f x).length - 1) true)
    simp only [List.length_replicate] at h9
    have h10 := run_failWC MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
      (bitEncode w).reverse
    have h11 := run_failAcc MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
      MS.inputAlphabet MS.outputAlphabet (delimit (bitEncode (f x))).reverse
    have hrun : (flip bind (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
        MS.inputAlphabet MS.outputAlphabet).step)^[
        ((delimit (bitEncode (f x))).reverse.length + 1) +
        ((bitEncode w).reverse.length + 1) +
        (w.length - q.eval (f x).length - 1 + 1) + (q.eval (f x).length + 1) +
        ((f x).length + 1) + stH + ((f x).length + 1) + mF +
        ((bitEncode x).reverse.length + 1) + (w.length + 1) + (x.length + 1)]
        (some (initList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet) (delimit (bitEncode x) ++ bitEncode w))) =
        some (haltList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
          MS.inputAlphabet MS.outputAlphabet)
          (List.map MS.outputAlphabet.invFun
            [decide (w.length ≤ q.eval (f x).length) && S (f x, w)])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
        Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
        Function.iterate_add_apply, h7, Function.iterate_add_apply, h8,
        Function.iterate_add_apply, h9, Function.iterate_add_apply, h10]
      have hout : List.map MS.outputAlphabet.invFun
          [decide (w.length ≤ q.eval (f x).length) && S (f x, w)] =
          [MS.outputAlphabet.symm false] := by
        simp only [hwle, decide_false, Bool.false_and, List.map_cons, List.map_nil]
        rfl
      exact h11.trans
        (congrArg (fun u => some (haltList (N MF.tm MS.tm q MF.inputAlphabet MF.outputAlphabet
            MS.inputAlphabet MS.outputAlphabet) u)) hout.symm)
    refine ⟨_, ?_, hrun⟩
    have hbw : (bitEncode w).length = 3 * w.length := len_bitEncode_list w
    have hbx : (bitEncode x).length = 3 * x.length := len_bitEncode_list x
    have hbl : b * (L + 1) ≤ 2 * b * (L ^ k + 1) := by
      have : b * (L + 1) ≤ b * (L ^ k + 2) := Nat.mul_le_mul_left b (by omega)
      have : 2 * b * (L ^ k + 1) = b * (L ^ k + 1) + b * (L ^ k + 1) := by ring
      have : b ≤ b * (L ^ k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have : b * (L ^ k + 2) = b * (L ^ k + 1) + b := by ring
      omega
    have hCmul : C * (L ^ k + 1) =
        (q.natDegree + 1) * (8 * q.eval 1 * (2 * (b + 1)) ^ k + 8 * q.eval 1 + 4) * (L ^ k + 1) +
        a * ((2 * B) ^ k + 1) * (L ^ k + 1) + (12 * b + 40) * (L ^ k + 1) := by
      simp only [C]; ring
    have hmul : (12 * b + 40) * (L ^ k + 1) = 12 * b * (L ^ k + 1) + 40 * (L ^ k + 1) := by ring
    have h12b : 12 * b * (L ^ k + 1) =
        4 * b * (L ^ k + 1) + 4 * b * (L ^ k + 1) + 4 * b * (L ^ k + 1) := by ring
    have h4b : 4 * b * (L ^ k + 1) = 2 * b * (L ^ k + 1) + 2 * b * (L ^ k + 1) := by ring
    have h2b : 2 * b * (L ^ k + 1) = b * (L ^ k + 1) + b * (L ^ k + 1) := by ring
    have h2bl : 2 * b * (L + 1) = b * (L + 1) + b * (L + 1) := by ring
    simp only [List.length_reverse]
    omega
