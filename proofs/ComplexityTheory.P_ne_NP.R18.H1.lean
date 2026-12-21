import OMAReductions.R_ComplexityTheory_P_ne_NP_R18

-- Step ComplexityTheory.P_ne_NP.R18.H1: bounded-length check + negated decider on delimit x ++ w is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR18H1

private inductive Aux | inp | acc | nStk | wLen | bud | tmp | nTmp deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .nStk, .wLen, .bud, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p : Polynomial ℕ)
  | px | pw
  | hAdd (j : Fin (p.natDegree + 1))
  | hMulMove (j : Fin p.natDegree)
  | hMulOuter (j : Fin p.natDegree)
  | hMulCopy (j : Fin p.natDegree)
  | hMulRest (j : Fin p.natDegree)
  | drainN | cmp | okDrainBud | mv | failDrainW | failDrainAcc
  deriving DecidableEq

private def phEquiv (p : Polynomial ℕ) :
    Ph p ≃ Fin 8 ⊕ Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree) where
  toFun
    | .px => .inl 0
    | .pw => .inl 1
    | .drainN => .inl 2
    | .cmp => .inl 3
    | .okDrainBud => .inl 4
    | .mv => .inl 5
    | .failDrainW => .inl 6
    | .failDrainAcc => .inl 7
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j))
    | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j))
    | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .pw
    | .inl ⟨2, _⟩ => .drainN
    | .inl ⟨3, _⟩ => .cmp
    | .inl ⟨4, _⟩ => .okDrainBud
    | .inl ⟨5, _⟩ => .mv
    | .inl ⟨6, _⟩ => .failDrainW
    | .inl ⟨7, _⟩ => .failDrainAcc
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j
    | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j
    | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
  left_inv := by
    rintro (_ | _ | j | j | j | j | j | _ | _ | _ | _ | _ | _) <;> rfl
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
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS M p q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p q)
  | .load f q => .load (fun v => (f v.1, v.2)) (lS M p q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS M p q₁) (lS M p q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def pushMany (M : FinTM2) (p : Polynomial ℕ) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | 0, q => q
  | m + 1, q => .push (.inl k) (fun _ => true) (pushMany M p k m q)

private def prg (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph p → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | .inl l => lS M p (M.m l)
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
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .px)
        (.push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pw)
  | .inr .pw =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .wLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pw)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAdd j) =>
    pushMany M p .bud (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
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
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainN)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cmp)
  | .inr .cmp =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .bud) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .cmp)
           (.load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .failDrainW))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud)
  | .inr .okDrainBud =>
    .pop (.inl .bud) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .okDrainBud)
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
  | .inr .failDrainW =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failDrainW)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failDrainAcc)
  | .inr .failDrainAcc =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failDrainAcc)
        (.push (.inr M.k₁) (fun _ => eOut.symm true) <|
         .load (fun v => (v.1, none)) <| .halt)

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
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p eIn eOut }

private def mk (M : FinTM2) (i a n w b t nt : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .nStk => n
  | .inl .wLen => w
  | .inl .bud => b
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inr k => S k

@[simp] private lemma ur (M : FinTM2) (i a n w b t nt : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (v : List (M.Γ k)) :
    update (mk M i a n w b t nt S) (.inr k) v = mk M i a n w b t nt (update S k v) := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _ | _) | j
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

private def lC (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c : M.Cfg) : (N M p eIn eOut).Cfg :=
  { l := c.l.map Sum.inl, var := (c.var, none), stk := mk M [] [] [] [] [] [] [] c.stk }

private lemma stepAux_lS (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lS M p q) (v, none) (mk M [] [] [] [] [] [] [] S) =
      lC M p eIn eOut (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    simp only [lS, TM2.stepAux, mk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    simp only [lS, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lS, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [lS, TM2.stepAux, lC]; rfl
  | halt => simp [lS, TM2.stepAux, lC]; rfl

private lemma iter_lC (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (n : ℕ) (oc : Option M.Cfg) :
    (flip bind (N M p eIn eOut).step)^[n] (Option.map (lC M p eIn eOut) oc) =
      Option.map (lC M p eIn eOut) ((flip bind M.step)^[n] oc) := by
  induction n generalizing oc with
  | zero => rfl
  | succ n ih =>
    cases oc with
    | none => exact ih none
    | some c =>
      change (flip bind (N M p eIn eOut).step)^[n] ((N M p eIn eOut).step (lC M p eIn eOut c)) =
        Option.map (lC M p eIn eOut) ((flip bind M.step)^[n] (M.step c))
      have hst : (N M p eIn eOut).step (lC M p eIn eOut c) =
          Option.map (lC M p eIn eOut) (M.step c) := by
        rcases c with ⟨_ | l, var, stk⟩
        · rfl
        · simp only [FinTM2.step, TM2.step, lC, Option.map_some, N, prg]
          exact congrArg some (stepAux_lS M p eIn eOut (M.m l) var stk)
      rw [hst]
      exact ih (M.step c)

private lemma stepAux_pushMany_bud (M : FinTM2) (p : Polynomial ℕ)
    (m : ℕ) (q : TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool))
    (v : M.σ × Option Bool) (a n w b : List Bool) :
    TM2.stepAux (pushMany M p .bud m q) v (mk M [] a n w b [] [] (fun _ => [])) =
      TM2.stepAux q v (mk M [] a n w (List.replicate m true ++ b) [] [] (fun _ => [])) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hupd : update (mk M [] a n w b [] [] (fun _ => [])) (.inl .bud) (true :: b) =
        mk M [] a n w (true :: b) [] [] (fun _ => []) := by
      funext j; rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hupd, ih (true :: b)]
    congr 1
    funext j; rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x rest acc nS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode x) ++ rest) acc nS [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .pw), var := (M.initialState, none),
             stk := mk M rest ((bitEncode (delimit x)).reverse ++ acc)
               (List.replicate x.length true ++ nS) [] [] [] [] (fun _ => []) } := by
  induction x generalizing acc nS with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hbe1 : bitEncode ([false] : List Bool) = [true, false, false] := rfl
    simp only [delimit, hbe0, hbe1]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.cons_append, List.head?, List.tail, beq_iff_eq, cond,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.length_nil, List.replicate_zero]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbeX : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have hbeD : bitEncode (delimit (b :: xs)) =
        true :: true :: false :: true :: b :: false :: bitEncode (delimit xs) := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (b :: xs)) ++ rest) acc nS [] [] [] []
                  (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode xs) ++ rest)
                 (false :: b :: true :: false :: true :: true :: acc) (true :: nS) [] [] [] []
                 (fun _ => []) } := by
      rw [hbeX]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbeD, List.replicate_succ', List.append_assoc]

private lemma run_pw (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (w acc nS wS : List Bool) :
    (flip bind (N M p eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .pw), var := (M.initialState, none),
              stk := mk M (bitEncode w) acc nS wS [] [] [] (fun _ => []) }) =
      some { l := some (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none),
             stk := mk M [] ((bitEncode w).reverse ++ acc) nS
               (List.replicate w.length true ++ wS) [] [] [] (fun _ => []) } := by
  induction w generalizing acc wS with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, beq_iff_eq, cond, List.reverse_nil,
      List.nil_append, List.length_nil, List.replicate_zero]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b ws ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: ws) = true :: b :: false :: bitEncode ws := rfl
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .pw), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: ws)) acc nS wS [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pw), var := (M.initialState, none),
               stk := mk M (bitEncode ws) (false :: b :: true :: acc) nS (true :: wS) [] [] []
                 (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext j
    rcases j with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbe, List.replicate_succ', List.append_assoc]

private lemma run_hMulRest (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a w b t : List Bool) (k r : ℕ) :
    (flip bind (N M p eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate r true) w b t (List.replicate k true)
                (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a (List.replicate (k + r) true) w b t [] (fun _ => []) } := by
  induction k generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate r true) w b t (List.replicate (k + 1) true)
                  (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate (r + 1) true) w b t (List.replicate k true)
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulCopy (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a w t : List Bool) (k b nt : ℕ) :
    (flip bind (N M p eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate k true) w (List.replicate b true) t
                (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
             stk := mk M [] a [] w (List.replicate (k + b) true) t
               (List.replicate (k + nt) true) (fun _ => []) } := by
  induction k generalizing b nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate (k + 1) true) w (List.replicate b true) t
                  (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate k true) w (List.replicate (b + 1) true) t
                 (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (b + 1) (nt + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulOuter (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a w : List Bool) (n m b : ℕ) :
    (flip bind (N M p eIn eOut).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate n true) w (List.replicate b true)
                (List.replicate m true) [] (fun _ => []) }) =
      some { l := some (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
             var := (M.initialState, none),
             stk := mk M [] a (List.replicate n true) w (List.replicate (m * n + b) true)
               [] [] (fun _ => []) } := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) w (List.replicate b true)
                  (List.replicate (m + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) w (List.replicate b true)
                 (List.replicate m true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have h2 := run_hMulCopy M p eIn eOut j a w (List.replicate m true) n b 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulRest M p eIn eOut j a w (List.replicate (n + b) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + b)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_hMulMove (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (j : Fin p.natDegree) (a n w : List Bool) (k t : ℕ) :
    (flip bind (N M p eIn eOut).step)^[k + 1]
      (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
              stk := mk M [] a n w (List.replicate k true) (List.replicate t true) []
                (fun _ => []) }) =
      some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
             stk := mk M [] a n w [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  induction k generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
                stk := mk M [] a n w (List.replicate (k + 1) true) (List.replicate t true) []
                  (fun _ => []) }) =
        some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
               stk := mk M [] a n w (List.replicate k true) (List.replicate (t + 1) true) []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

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

private lemma run_horner_from (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a w : List Bool) (n : ℕ) (rem : ℕ) (hrem : rem ≤ p.natDegree) :
    ∃ steps ≤ rem * (p.eval (n + 1) * (2 * n + 4) + 3) + 1,
      (flip bind (N M p eIn eOut).step)^[steps]
        (some { l := some (.inr (.hAdd ⟨p.natDegree - rem, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) w
                  (List.replicate (horner p n (p.natDegree - rem) * n) true) [] []
                  (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) w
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
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, ← List.replicate_add, hcoeff]
  | succ r ih =>
    set idx := p.natDegree - (r + 1) with hidx
    have hlt : idx < p.natDegree := by omega
    have hnext : idx + 1 = p.natDegree - r := by omega
    have hadd_val : p.coeff (p.natDegree - idx) + horner p n idx * n = horner p n (idx + 1) := by
      rw [horner, Nat.add_comm]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr (.hAdd ⟨idx, by omega⟩)),
                var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) w
                  (List.replicate (horner p n idx * n) true) [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove ⟨idx, hlt⟩)),
               var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) w
                 (List.replicate (horner p n (idx + 1)) true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind]
      simp only [FinTM2.step, TM2.step, N, prg]
      erw [stepAux_pushMany_bud]
      simp only [hlt, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, ← List.replicate_add, hadd_val]
    have h2 := run_hMulMove M p eIn eOut ⟨idx, hlt⟩ a (List.replicate n true) w
      (horner p n (idx + 1)) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter M p eIn eOut ⟨idx, hlt⟩ a w n (horner p n (idx + 1)) 0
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
    (a n w b : List Bool) :
    (flip bind (N M p eIn eOut).step)^[n.length + 1]
      (some { l := some (.inr .drainN), var := (M.initialState, none),
              stk := mk M [] a n w b [] [] (fun _ => []) }) =
      some { l := some (.inr .cmp), var := (M.initialState, none),
             stk := mk M [] a [] w b [] [] (fun _ => []) } := by
  induction n with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .drainN), var := (M.initialState, none),
                stk := mk M [] a (c :: cs) w b [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none),
               stk := mk M [] a cs w b [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_cmp_le (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (m B : ℕ) (h : m ≤ B) :
    (flip bind (N M p eIn eOut).step)^[m + 1]
      (some { l := some (.inr .cmp), var := (M.initialState, none),
              stk := mk M [] a [] (List.replicate m true) (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .okDrainBud), var := (M.initialState, none),
             stk := mk M [] a [] [] (List.replicate (B - m) true) [] [] (fun _ => []) } := by
  induction m generalizing B with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    cases B with
    | zero => omega
    | succ B =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .cmp), var := (M.initialState, none),
                  stk := mk M [] a [] (List.replicate (m + 1) true) (List.replicate (B + 1) true)
                    [] [] (fun _ => []) }) =
          some { l := some (.inr .cmp), var := (M.initialState, none),
                 stk := mk M [] a [] (List.replicate m true) (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
        rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih B (by omega)]
      simp

private lemma run_cmp_gt (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (m B : ℕ) (h : B < m) :
    (flip bind (N M p eIn eOut).step)^[B + 1]
      (some { l := some (.inr .cmp), var := (M.initialState, none),
              stk := mk M [] a [] (List.replicate m true) (List.replicate B true) [] []
                (fun _ => []) }) =
      some { l := some (.inr .failDrainW), var := (M.initialState, none),
             stk := mk M [] a [] (List.replicate (m - B - 1) true) [] [] [] (fun _ => []) } := by
  induction B generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, mk, List.replicate_succ, List.replicate_zero, List.head?, List.tail,
        Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ B ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : flip bind (N M p eIn eOut).step
          (some { l := some (.inr .cmp), var := (M.initialState, none),
                  stk := mk M [] a [] (List.replicate (m + 1) true) (List.replicate (B + 1) true)
                    [] [] (fun _ => []) }) =
          some { l := some (.inr .cmp), var := (M.initialState, none),
                 stk := mk M [] a [] (List.replicate m true) (List.replicate B true) [] []
                   (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
        rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1, ih m (by omega)]
      simp

private lemma run_okDrainBud (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a b : List Bool) :
    (flip bind (N M p eIn eOut).step)^[b.length + 1]
      (some { l := some (.inr .okDrainBud), var := (M.initialState, none),
              stk := mk M [] a [] [] b [] [] (fun _ => []) }) =
      some { l := some (.inr .mv), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] [] (fun _ => []) } := by
  induction b with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .okDrainBud), var := (M.initialState, none),
                stk := mk M [] a [] [] (c :: cs) [] [] (fun _ => []) }) =
        some { l := some (.inr .okDrainBud), var := (M.initialState, none),
               stk := mk M [] a [] [] cs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_mv (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M p eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .mv), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] [] [] [] [] []
               (update (fun _ => []) M.k₀ (a.reverse.map eIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .mv), var := (M.initialState, none),
                stk := mk M [] (c :: cs) [] [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mv), var := (M.initialState, none),
               stk := mk M [] cs [] [] [] [] [] (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | q
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hq : q = M.k₀
        · subst hq; simp [mk, update]
        · simp [mk, update, hq]
    rw [h1, ih]
    simp

private lemma run_failDrainW (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a w : List Bool) :
    (flip bind (N M p eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .failDrainW), var := (M.initialState, none),
              stk := mk M [] a [] w [] [] [] (fun _ => []) }) =
      some { l := some (.inr .failDrainAcc), var := (M.initialState, none),
             stk := mk M [] a [] [] [] [] [] (fun _ => []) } := by
  induction w with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .failDrainW), var := (M.initialState, none),
                stk := mk M [] a [] (c :: cs) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .failDrainW), var := (M.initialState, none),
               stk := mk M [] a [] cs [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_failDrainAcc (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) :
    (flip bind (N M p eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .failDrainAcc), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] [] (fun _ => []) }) =
      some (haltList (N M p eIn eOut) [eOut.symm true]) := by
  induction a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | q
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hq : q = M.k₁
      · subst hq; simp [mk, update]; try rfl
      · simp [mk, update, hq]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn eOut).step
        (some { l := some (.inr .failDrainAcc), var := (M.initialState, none),
                stk := mk M [] (c :: cs) [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .failDrainAcc), var := (M.initialState, none),
               stk := mk M [] cs [] [] [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private def negEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

private lemma lC_initList (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none),
       stk := mk M [] [] [] [] [] [] [] (update (fun _ => []) M.k₀ (l.map eIn.symm)) } :
      (N M p eIn eOut).Cfg) =
      lC M p eIn eOut (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext q; rcases q with (_ | _ | _ | _ | _ | _ | _) | q
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : q = M.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma lC_haltList (M : FinTM2) (p : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (out : List (M.Γ M.k₁)) :
    lC M p eIn eOut (haltList M out) = haltList (N M p eIn eOut) out := by
  simp only [haltList, lC, N, Option.map_none]
  congr 1; funext q; rcases q with (_ | _ | _ | _ | _ | _ | _) | q
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : q = M.k₁
    · subst h; simp [mk]; try rfl
    · simp [mk, h]

private lemma bitEncode_append (a b : List Bool) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change true :: c :: false :: bitEncode (cs ++ b) =
      true :: c :: false :: (bitEncode cs ++ bitEncode b)
    rw [ih]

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

end OMA.PneNPR18H1

open OMA.PneNPR18H1 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18.H1 := by
  intro p D ⟨M⟩
  let T : Polynomial ℕ :=
    C (p.natDegree + 1) * (p.comp (X + 1) * (2 * X + 5) + 4) + 5 * X + 10 + M.time.comp (X + 2)
  refine ⟨{
    tm := N M.tm p M.inputAlphabet M.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet.trans negEquiv
    time := T
    outputsFun := fun xw => ?_
  }⟩
  rcases xw with ⟨x, w⟩
  change TM2OutputsInTime (N M.tm p M.inputAlphabet M.outputAlphabet)
    (List.map id (delimit (bitEncode x) ++ bitEncode w))
    (some (List.map (M.outputAlphabet.trans negEquiv).invFun
      [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)]))
    (T.eval (delimit (bitEncode x) ++ bitEncode w).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ T.eval (delimit (bitEncode x) ++ bitEncode w).length,
      (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[n]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode w))) =
      some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
        (List.map (M.outputAlphabet.trans negEquiv).invFun
          [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)])) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N M.tm p M.inputAlphabet M.outputAlphabet)
      (delimit (bitEncode x) ++ bitEncode w) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] []
          (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  have h1 := run_px M.tm p M.inputAlphabet M.outputAlphabet x (bitEncode w) [] []
  simp only [List.append_nil] at h1
  have h2 := run_pw M.tm p M.inputAlphabet M.outputAlphabet w
    (bitEncode (delimit x)).reverse (List.replicate x.length true) []
  simp only [List.append_nil] at h2
  have hacc : (bitEncode w).reverse ++ (bitEncode (delimit x)).reverse =
      (bitEncode (delimit x ++ w)).reverse := by
    rw [bitEncode_append, List.reverse_append]
  rw [hacc] at h2
  obtain ⟨stH, hstH, h3⟩ := run_horner_from M.tm p M.inputAlphabet M.outputAlphabet
    (bitEncode (delimit x ++ w)).reverse (List.replicate w.length true)
    x.length p.natDegree le_rfl
  simp only [Nat.sub_self, horner, Nat.zero_mul, List.replicate_zero] at h3
  have h4 := run_drainN M.tm p M.inputAlphabet M.outputAlphabet
    (bitEncode (delimit x ++ w)).reverse (List.replicate x.length true)
    (List.replicate w.length true) (List.replicate (p.eval x.length) true)
  simp only [List.length_replicate] at h4
  set L := (delimit (bitEncode x) ++ bitEncode w).length with hLdef
  have hL : L = 6 * x.length + 1 + 3 * w.length := by
    simp only [hLdef, List.length_append, length_delimit, len_bitEncode_list]; omega
  have haccLen : (bitEncode (delimit x ++ w)).reverse.length = L + 2 := by
    simp only [List.length_reverse, len_bitEncode_list, List.length_append, length_delimit]; omega
  have hpe : p.eval x.length ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
  have hpe1 : p.eval (x.length + 1) ≤ p.eval (L + 1) := poly_eval_mono p (by omega)
  have hT : T.eval L =
      (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) + 5 * L + 10 + M.time.eval (L + 2) := by
    simp only [T, eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_one, eval_ofNat]
  by_cases hle : w.length ≤ p.eval x.length
  · have h5 := run_cmp_le M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse w.length (p.eval x.length) hle
    have h6 := run_okDrainBud M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse (List.replicate (p.eval x.length - w.length) true)
    simp only [List.length_replicate] at h6
    have h7 := run_mv M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse []
    have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
      funext j; by_cases h : j = M.tm.k₀
      · subst h; simp [update]
      · simp [update, h]
    rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h7
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun (delimit x ++ w)
    have h8 := iter_lC M.tm p M.inputAlphabet M.outputAlphabet k
      (some (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode (delimit x ++ w)))))
    have hrun : (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[
        k + ((bitEncode (delimit x ++ w)).reverse.length + 1) +
        (p.eval x.length - w.length + 1) + (w.length + 1) + (x.length + 1) +
        stH + (w.length + 1) + (x.length + 1)]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode w))) =
        some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (List.map (M.outputAlphabet.trans negEquiv).invFun
            [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
        Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
        Function.iterate_add_apply, h7]
      change (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[k]
        (Option.map (lC M.tm p M.inputAlphabet M.outputAlphabet) (some _)) = _
      have hout : List.map (M.outputAlphabet.trans negEquiv).invFun
          [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)] =
          List.map M.outputAlphabet.invFun [D (delimit x ++ w)] := by
        simp [hle, negEquiv]
      exact h8.trans
        ((congrArg (Option.map (lC M.tm p M.inputAlphabet M.outputAlphabet)) hk).trans
          ((congrArg some (lC_haltList M.tm p M.inputAlphabet M.outputAlphabet _)).trans
            (congrArg (fun u => some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet) u))
              hout.symm)))
    refine ⟨_, ?_, hrun⟩
    have hk_le : k ≤ M.time.eval (L + 2) := by
      have hlen : (bitEncode (delimit x ++ w)).length = L + 2 := by
        simpa [List.length_reverse] using haccLen
      rw [← hlen]; exact hkl
    have hstH_le : stH ≤ p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + 1 := by
      have hmul1 : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (L + 1) * (2 * L + 5) :=
        Nat.mul_le_mul hpe1 (by omega)
      have hmul2 : p.natDegree * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
          p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsplitT : (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) =
        p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + (p.eval (L + 1) * (2 * L + 5) + 4) := by
      ring
    have hpe_mul : p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 5) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [hT, hsplitT, haccLen]
    omega
  · have hgt : p.eval x.length < w.length := Nat.lt_of_not_ge hle
    have h5 := run_cmp_gt M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse w.length (p.eval x.length) hgt
    have h6 := run_failDrainW M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse (List.replicate (w.length - p.eval x.length - 1) true)
    simp only [List.length_replicate] at h6
    have h7 := run_failDrainAcc M.tm p M.inputAlphabet M.outputAlphabet
      (bitEncode (delimit x ++ w)).reverse
    have hrun : (flip bind (N M.tm p M.inputAlphabet M.outputAlphabet).step)^[
        ((bitEncode (delimit x ++ w)).reverse.length + 1) +
        (w.length - p.eval x.length - 1 + 1) + (p.eval x.length + 1) + (x.length + 1) +
        stH + (w.length + 1) + (x.length + 1)]
        (some (initList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode x) ++ bitEncode w))) =
        some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet)
          (List.map (M.outputAlphabet.trans negEquiv).invFun
            [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4,
        Function.iterate_add_apply, h5, Function.iterate_add_apply, h6]
      have hout : List.map (M.outputAlphabet.trans negEquiv).invFun
          [decide (w.length ≤ p.eval x.length) && !D (delimit x ++ w)] =
          [M.outputAlphabet.symm true] := by
        simp [hle, negEquiv]
      exact h7.trans
        (congrArg (fun u => some (haltList (N M.tm p M.inputAlphabet M.outputAlphabet) u))
          hout.symm)
    refine ⟨_, ?_, hrun⟩
    have hstH_le : stH ≤ p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + 1 := by
      have hmul1 : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (L + 1) * (2 * L + 5) :=
        Nat.mul_le_mul hpe1 (by omega)
      have hmul2 : p.natDegree * (p.eval (x.length + 1) * (2 * x.length + 4) + 3) ≤
          p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hsplitT : (p.natDegree + 1) * (p.eval (L + 1) * (2 * L + 5) + 4) =
        p.natDegree * (p.eval (L + 1) * (2 * L + 5) + 4) + (p.eval (L + 1) * (2 * L + 5) + 4) := by
      ring
    have hpe_mul : p.eval (L + 1) ≤ p.eval (L + 1) * (2 * L + 5) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [hT, hsplitT, haccLen]
    omega
