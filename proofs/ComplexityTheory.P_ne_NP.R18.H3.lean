import OMAReductions.R_ComplexityTheory_P_ne_NP_R18

-- Step ComplexityTheory.P_ne_NP.R18.H3: unary budget padding + tail of output is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR18H3

private inductive Aux | inp | acc | nStk | powStk | tmp | nTmp deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .nStk, .powStk, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (k : ℕ)
  | px
  | powMove (j : Fin k)
  | powOuter (j : Fin k)
  | powCopy (j : Fin k)
  | powRest (j : Fin k)
  | addK | drainN | emitRep | mv | dropHead
  deriving DecidableEq

private def phEquiv (k : ℕ) : Ph k ≃ Fin 6 ⊕ (Fin 4 × Fin k) where
  toFun
    | .px => .inl 0
    | .addK => .inl 1
    | .drainN => .inl 2
    | .emitRep => .inl 3
    | .mv => .inl 4
    | .dropHead => .inl 5
    | .powMove j => .inr (0, j)
    | .powOuter j => .inr (1, j)
    | .powCopy j => .inr (2, j)
    | .powRest j => .inr (3, j)
  invFun
    | .inl ⟨0, _⟩ => .px
    | .inl ⟨1, _⟩ => .addK
    | .inl ⟨2, _⟩ => .drainN
    | .inl ⟨3, _⟩ => .emitRep
    | .inl ⟨4, _⟩ => .mv
    | .inl ⟨5, _⟩ => .dropHead
    | .inr (⟨0, _⟩, j) => .powMove j
    | .inr (⟨1, _⟩, j) => .powOuter j
    | .inr (⟨2, _⟩, j) => .powCopy j
    | .inr (⟨3, _⟩, j) => .powRest j
  left_inv := by
    rintro (_ | j | j | j | j | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (i | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private instance (k : ℕ) : Fintype (Ph k) :=
  Fintype.ofEquiv _ (phEquiv k).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type :=
  fun s => Sum.casesOn s (fun _ => Bool) M.Γ

private def lS (M : FinTM2) (k : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph k) (M.σ × Option Bool)
  | .push s f q => .push (.inr s) (fun v => f v.1) (lS M k q)
  | .peek s f q => .peek (.inr s) (fun v o => (f v.1 o, v.2)) (lS M k q)
  | .pop s f q => .pop (.inr s) (fun v o => (f v.1 o, v.2)) (lS M k q)
  | .load f q => .load (fun v => (f v.1, v.2)) (lS M k q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS M k q₁) (lS M k q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .dropHead

private def pushMany (M : FinTM2) (k : ℕ) (s : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph k) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph k) (M.σ × Option Bool)
  | 0, q => q
  | m + 1, q => .push (.inl s) (fun _ => true) (pushMany M k s m q)

private def prg (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) :
    M.Λ ⊕ Ph k → TM2.Stmt (G M) (M.Λ ⊕ Ph k) (M.σ × Option Bool)
  | .inl l => lS M k (M.m l)
  | .inr .px =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .px)
        (.push (.inl .acc) (fun _ => false) <|
         .push (.inl .powStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         if h : 0 < k then
           .goto fun _ => .inr (.powMove ⟨0, h⟩)
         else
           .goto fun _ => .inr .addK)
  | .inr (.powMove j) =>
    .pop (.inl .powStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powMove j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powOuter j))
  | .inr (.powOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powCopy j))
        (.load (fun v => (v.1, none)) <|
         if h : j.val + 1 < k then
           .goto fun _ => .inr (.powMove ⟨j.val + 1, h⟩)
         else
           .goto fun _ => .inr .addK)
  | .inr (.powCopy j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .powStk) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powCopy j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powRest j))
  | .inr (.powRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powRest j))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.powOuter j))
  | .inr .addK =>
    pushMany M k .powStk k <|
      .goto fun _ => .inr .drainN
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainN)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .emitRep)
  | .inr .emitRep =>
    .pop (.inl .powStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .emitRep)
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
  | .inr .dropHead =>
    .pop (.inr M.k₁) (fun v _ => v) <|
    .pop (.inr M.k₁) (fun v _ => v) <|
    .pop (.inr M.k₁) (fun v _ => v) <|
    .halt

private def N (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph k
    main := .inr .px
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M k eIn }

private def mk (M : FinTM2) (i a n p t nt : List Bool) (S : ∀ s, List (M.Γ s)) :
    ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .nStk => n
  | .inl .powStk => p
  | .inl .tmp => t
  | .inl .nTmp => nt
  | .inr s => S s

@[simp] private lemma ur (M : FinTM2) (i a n p t nt : List Bool) (S : ∀ s, List (M.Γ s))
    (s : M.K) (v : List (M.Γ s)) :
    update (mk M i a n p t nt S) (.inr s) v = mk M i a n p t nt (update S s v) := by
  funext j; rcases j with (_ | _ | _ | _ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : j = s
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lC (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (c : M.Cfg) : (N M k eIn).Cfg :=
  { l := match c.l with | some l => some (.inl l) | none => some (.inr .dropHead)
    var := (c.var, none)
    stk := mk M [] [] [] [] [] [] c.stk }

private lemma stepAux_lS (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ s, List (M.Γ s)) :
    TM2.stepAux (lS M k q) (v, none) (mk M [] [] [] [] [] [] S) =
      lC M k eIn (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push s f q ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih v (update S s (f v :: S s))
  | peek s f q ih =>
    simp only [lS, TM2.stepAux, mk]
    exact ih (f v (S s).head?) S
  | pop s f q ih =>
    simp only [lS, TM2.stepAux, mk]
    rw [ur]
    exact ih (f v (S s).head?) (update S s (S s).tail)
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

private lemma iter_lC_active (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) :
    ∀ (n : ℕ) (c : M.Cfg) (out : List (M.Γ M.k₁)),
      (flip bind M.step)^[n] (some c) = some (haltList M out) →
      ∃ m ≤ n, (flip bind (N M k eIn).step)^[m] (some (lC M k eIn c)) =
        some (lC M k eIn (haltList M out)) := by
  intro n
  induction n with
  | zero =>
    intro c out h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    exact ⟨0, le_rfl, by simp [h]⟩
  | succ n ih =>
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
      have hstN : flip bind (N M k eIn).step (some (lC M k eIn ⟨some l, var, stk⟩)) =
          some (lC M k eIn (TM2.stepAux (M.m l) var stk)) := by
        simp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M k eIn (M.m l) var stk)
      rw [hstN]
      exact hrun

private lemma step_dropHead (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (out : List (M.Γ M.k₁)) :
    flip bind (N M k eIn).step (some (lC M k eIn (haltList M out))) =
      some (haltList (N M k eIn) out.tail.tail.tail) := by
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, haltList, N, prg,
    TM2.stepAux, mk]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
  rcases q with (_ | _ | _ | _ | _ | _) | q
  · simp [mk, update]
  · simp [mk, update]
  · simp [mk, update]
  · simp [mk, update]
  · simp [mk, update]
  · simp [mk, update]
  · by_cases hq : q = M.k₁
    · subst hq; simp [mk, update]; try rfl
    · simp [mk, update, hq]

private lemma stepAux_pushMany_pow (M : FinTM2) (k : ℕ)
    (m : ℕ) (q : TM2.Stmt (G M) (M.Λ ⊕ Ph k) (M.σ × Option Bool))
    (v : M.σ × Option Bool) (a n p : List Bool) :
    TM2.stepAux (pushMany M k .powStk m q) v (mk M [] a n p [] [] (fun _ => [])) =
      TM2.stepAux q v (mk M [] a n (List.replicate m true ++ p) [] [] (fun _ => [])) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hupd : update (mk M [] a n p [] [] (fun _ => [])) (.inl .powStk) (true :: p) =
        mk M [] a n (true :: p) [] [] (fun _ => []) := by
      funext j; rcases j with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hupd, ih (true :: p)]
    congr 1
    funext j; rcases j with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (x acc nS : List Bool) :
    (flip bind (N M k eIn).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (bitEncode x) acc nS [] [] [] (fun _ => []) }) =
      some { l := some (.inr (if h : 0 < k then .powMove ⟨0, h⟩ else .addK)),
             var := (M.initialState, none),
             stk := mk M [] ((delimit (bitEncode x)).reverse ++ acc)
               (List.replicate x.length true ++ nS) [true] [] [] (fun _ => []) } := by
  induction x generalizing acc nS with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe0]
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceDIte, List.length_nil, Nat.zero_add, delimit, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.replicate_zero, List.singleton_append]
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk,
        List.head?, List.tail, beq_iff_eq, cond]
      simp only [hk, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    · simp only [hk, ↓reduceDIte, List.length_nil, Nat.zero_add, delimit, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.replicate_zero, List.singleton_append]
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk,
        List.head?, List.tail, beq_iff_eq, cond]
      simp only [hk, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: xs)) acc nS [] [] [] (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (bitEncode xs)
                 (false :: true :: b :: true :: true :: true :: acc) (true :: nS) [] [] []
                 (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, hbe, delimit, List.replicate_succ', List.append_assoc]

private lemma run_powRest (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin k) (a p t : List Bool) (c r : ℕ) :
    (flip bind (N M k eIn).step)^[c + 1]
      (some { l := some (.inr (.powRest j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate r true) p t (List.replicate c true)
                (fun _ => []) }) =
      some { l := some (.inr (.powOuter j)), var := (M.initialState, none),
             stk := mk M [] a (List.replicate (c + r) true) p t [] (fun _ => []) } := by
  induction c generalizing r with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr (.powRest j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate r true) p t (List.replicate (c + 1) true)
                  (fun _ => []) }) =
        some { l := some (.inr (.powRest j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate (r + 1) true) p t (List.replicate c true)
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (r + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_powCopy (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin k) (a t : List Bool) (c p nt : ℕ) :
    (flip bind (N M k eIn).step)^[c + 1]
      (some { l := some (.inr (.powCopy j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate c true) (List.replicate p true) t
                (List.replicate nt true) (fun _ => []) }) =
      some { l := some (.inr (.powRest j)), var := (M.initialState, none),
             stk := mk M [] a [] (List.replicate (c + p) true) t
               (List.replicate (c + nt) true) (fun _ => []) } := by
  induction c generalizing p nt with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr (.powCopy j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate (c + 1) true) (List.replicate p true) t
                  (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.powCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate c true) (List.replicate (p + 1) true) t
                 (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (p + 1) (nt + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_powOuter (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin k) (a : List Bool) (n m p : ℕ) :
    (flip bind (N M k eIn).step)^[m * (2 * n + 3) + 1]
      (some { l := some (.inr (.powOuter j)), var := (M.initialState, none),
              stk := mk M [] a (List.replicate n true) (List.replicate p true)
                (List.replicate m true) [] (fun _ => []) }) =
      some { l := some (.inr (if h : j.val + 1 < k then .powMove ⟨j.val + 1, h⟩ else .addK)),
             var := (M.initialState, none),
             stk := mk M [] a (List.replicate n true) (List.replicate (m * n + p) true)
               [] [] (fun _ => []) } := by
  induction m generalizing p with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    by_cases h : j.val + 1 < k
    · simp only [h, ↓reduceDIte]
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk,
        List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
      simp only [h, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    · simp only [h, ↓reduceDIte]
      rw [Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk,
        List.replicate_zero, List.head?, List.tail, Option.isSome, cond]
      simp only [h, ↓reduceDIte, TM2.stepAux]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    have hsplit : (m + 1) * (2 * n + 3) + 1 =
        (m * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr (.powOuter j)), var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) (List.replicate p true)
                  (List.replicate (m + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.powCopy j)), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) (List.replicate p true)
                 (List.replicate m true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have h2 := run_powCopy M k eIn j a (List.replicate m true) n p 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_powRest M k eIn j a (List.replicate (n + p) true)
      (List.replicate m true) n 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    rw [h1, Function.iterate_add_apply, h2, Function.iterate_add_apply, h3, ih (n + p)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_powMove (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin k) (a n : List Bool) (c t : ℕ) :
    (flip bind (N M k eIn).step)^[c + 1]
      (some { l := some (.inr (.powMove j)), var := (M.initialState, none),
              stk := mk M [] a n (List.replicate c true) (List.replicate t true) []
                (fun _ => []) }) =
      some { l := some (.inr (.powOuter j)), var := (M.initialState, none),
             stk := mk M [] a n [] (List.replicate (c + t) true) [] (fun _ => []) } := by
  induction c generalizing t with
  | zero =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond,
      Nat.zero_add]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ c ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr (.powMove j)), var := (M.initialState, none),
                stk := mk M [] a n (List.replicate (c + 1) true) (List.replicate t true) []
                  (fun _ => []) }) =
        some { l := some (.inr (.powMove j)), var := (M.initialState, none),
               stk := mk M [] a n (List.replicate c true) (List.replicate (t + 1) true) []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma run_pow_from (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (a : List Bool) (n rem : ℕ) (hrem : rem ≤ k) :
    ∃ steps ≤ rem * ((n + 1) ^ k * (2 * n + 4) + 2),
      (flip bind (N M k eIn).step)^[steps]
        (some { l := some (.inr (if h : k - rem < k then .powMove ⟨k - rem, h⟩ else .addK)),
                var := (M.initialState, none),
                stk := mk M [] a (List.replicate n true) (List.replicate (n ^ (k - rem)) true)
                  [] [] (fun _ => []) }) =
        some { l := some (.inr .addK), var := (M.initialState, none),
               stk := mk M [] a (List.replicate n true) (List.replicate (n ^ k) true)
                 [] [] (fun _ => []) } := by
  induction rem with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp
  | succ r ih =>
    set idx := k - (r + 1) with hidx
    have hlt : idx < k := by omega
    have hnext : idx + 1 = k - r := by omega
    have h1 := run_powMove M k eIn ⟨idx, hlt⟩ a (List.replicate n true) (n ^ idx) 0
    simp only [List.replicate_zero, Nat.add_zero] at h1
    have h2 := run_powOuter M k eIn ⟨idx, hlt⟩ a n (n ^ idx) 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    obtain ⟨st, hst, hrest⟩ := ih (by omega)
    have hpow_eq : n ^ idx * n = n ^ (k - r) := by rw [← pow_succ, hnext]
    rw [hpow_eq] at h2
    have hl_eq : (if h : idx + 1 < k then Ph.powMove ⟨idx + 1, h⟩ else Ph.addK) =
        (if h : k - r < k then Ph.powMove ⟨k - r, h⟩ else Ph.addK) := by
      simp only [hnext]
    rw [hl_eq] at h2
    refine ⟨st + ((n ^ idx * (2 * n + 3) + 1) + (n ^ idx + 1)), ?_, ?_⟩
    · have hle1 : n ^ idx ≤ (n + 1) ^ k :=
        le_trans (Nat.pow_le_pow_left (Nat.le_succ n) idx)
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
      have hmul : n ^ idx * (2 * n + 4) ≤ (n + 1) ^ k * (2 * n + 4) :=
        Nat.mul_le_mul_right _ hle1
      have hstep : (n ^ idx * (2 * n + 3) + 1) + (n ^ idx + 1) = n ^ idx * (2 * n + 4) + 2 := by
        ring
      have hmul2 : (r + 1) * ((n + 1) ^ k * (2 * n + 4) + 2) =
          r * ((n + 1) ^ k * (2 * n + 4) + 2) + ((n + 1) ^ k * (2 * n + 4) + 2) := by ring
      omega
    · simp only [hlt, ↓reduceDIte]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, h2]
      exact hrest

private lemma run_addK (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (a n : List Bool) (p : ℕ) :
    flip bind (N M k eIn).step
      (some { l := some (.inr .addK), var := (M.initialState, none),
              stk := mk M [] a n (List.replicate p true) [] [] (fun _ => []) }) =
      some { l := some (.inr .drainN), var := (M.initialState, none),
             stk := mk M [] a n (List.replicate (p + k) true) [] [] (fun _ => []) } := by
  dsimp only [flip, Bind.bind, Option.bind]
  simp only [FinTM2.step, TM2.step, N, prg]
  erw [stepAux_pushMany_pow]
  simp only [TM2.stepAux]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
  rcases q with (_ | _ | _ | _ | _ | _) | _ <;>
    simp [mk, ← List.replicate_add, Nat.add_comm]

private lemma run_drainN (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (a n p : List Bool) :
    (flip bind (N M k eIn).step)^[n.length + 1]
      (some { l := some (.inr .drainN), var := (M.initialState, none),
              stk := mk M [] a n p [] [] (fun _ => []) }) =
      some { l := some (.inr .emitRep), var := (M.initialState, none),
             stk := mk M [] a [] p [] [] (fun _ => []) } := by
  induction n with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr .drainN), var := (M.initialState, none),
                stk := mk M [] a (c :: cs) p [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none),
               stk := mk M [] a cs p [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_emitRep (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (a : List Bool) (m : ℕ) :
    (flip bind (N M k eIn).step)^[m + 1]
      (some { l := some (.inr .emitRep), var := (M.initialState, none),
              stk := mk M [] a [] (List.replicate m true) [] [] (fun _ => []) }) =
      some { l := some (.inr .mv), var := (M.initialState, none),
             stk := mk M [] ((bitEncode (List.replicate m false)).reverse ++ a) [] [] [] []
               (fun _ => []) } := by
  induction m generalizing a with
  | zero =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    simp only [Nat.zero_add, List.replicate_zero, hbe0, List.reverse_nil, List.nil_append]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (List.replicate (m + 1) false) =
        true :: false :: false :: bitEncode (List.replicate m false) := rfl
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr .emitRep), var := (M.initialState, none),
                stk := mk M [] a [] (List.replicate (m + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .emitRep), var := (M.initialState, none),
               stk := mk M [] (false :: false :: true :: a) [] (List.replicate m true) [] []
                 (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (false :: false :: true :: a)]
    congr 1; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, hbe, List.append_assoc]

private lemma run_mv (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (a : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M k eIn).step)^[a.length + 1]
      (some { l := some (.inr .mv), var := (M.initialState, none),
              stk := mk M [] a [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] [] [] [] []
               (update (fun _ => []) M.k₀ (a.reverse.map eIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M k eIn).step
        (some { l := some (.inr .mv), var := (M.initialState, none),
                stk := mk M [] (c :: cs) [] [] [] [] (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mv), var := (M.initialState, none),
               stk := mk M [] cs [] [] [] [] (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext q
      rcases q with (_ | _ | _ | _ | _ | _) | q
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

private lemma lC_initList (M : FinTM2) (k : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none),
       stk := mk M [] [] [] [] [] [] (update (fun _ => []) M.k₀ (l.map eIn.symm)) } :
      (N M k eIn).Cfg) =
      lC M k eIn (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext q; rcases q with (_ | _ | _ | _ | _ | _) | q
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : q = M.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma bitEncode_tail_drop3 (ys : List Bool) :
    (bitEncode ys).tail.tail.tail = bitEncode ys.tail := by
  cases ys with
  | nil => rfl
  | cons b rest => rfl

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

end OMA.PneNPR18H3

open OMA.PneNPR18H3 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18.H3 := by
  intro k g ⟨M⟩
  let Q : Polynomial ℕ := 2 * X + 1 + 3 * ((X + 1) ^ k + C k)
  let T : Polynomial ℕ :=
    C k * ((X + 1) ^ k * (2 * X + 4) + 2) + 4 * ((X + 1) ^ k + C k) + 4 * X + 10 +
      M.time.comp Q
  refine ⟨{
    tm := N M.tm k M.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := T
    outputsFun := fun x => ?_
  }⟩
  change TM2OutputsInTime (N M.tm k M.inputAlphabet)
    (List.map id (bitEncode x))
    (some (List.map M.outputAlphabet.invFun
      (bitEncode (g (x, List.replicate (x.length ^ k + k) false)).tail)))
    (T.eval (bitEncode x).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ T.eval (bitEncode x).length,
      (flip bind (N M.tm k M.inputAlphabet).step)^[n]
        (some (initList (N M.tm k M.inputAlphabet) (bitEncode x))) =
      some (haltList (N M.tm k M.inputAlphabet)
        (List.map M.outputAlphabet.invFun
          (bitEncode (g (x, List.replicate (x.length ^ k + k) false)).tail))) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N M.tm k M.inputAlphabet) (bitEncode x) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (bitEncode x) [] [] [] [] [] (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext q
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> rfl
  have h1 := run_px M.tm k M.inputAlphabet x [] []
  simp only [List.append_nil] at h1
  obtain ⟨stP, hstP, h2⟩ := run_pow_from M.tm k M.inputAlphabet
    (delimit (bitEncode x)).reverse x.length k le_rfl
  simp only [Nat.sub_self, pow_zero, List.replicate_one] at h2
  have h3 := run_addK M.tm k M.inputAlphabet
    (delimit (bitEncode x)).reverse (List.replicate x.length true) (x.length ^ k)
  have h4 := run_drainN M.tm k M.inputAlphabet
    (delimit (bitEncode x)).reverse (List.replicate x.length true)
    (List.replicate (x.length ^ k + k) true)
  simp only [List.length_replicate] at h4
  have h5 := run_emitRep M.tm k M.inputAlphabet
    (delimit (bitEncode x)).reverse (x.length ^ k + k)
  set inpM := delimit (bitEncode x) ++ bitEncode (List.replicate (x.length ^ k + k) false)
    with hinpM
  have hacc : (bitEncode (List.replicate (x.length ^ k + k) false)).reverse ++
      (delimit (bitEncode x)).reverse = inpM.reverse := by
    rw [hinpM, List.reverse_append]
  rw [hacc] at h5
  have h6 := run_mv M.tm k M.inputAlphabet inpM.reverse []
  have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
    funext j; by_cases h : j = M.tm.k₀
    · subst h; simp [update]
    · simp [update, h]
  rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h6
  obtain ⟨⟨stepsM, hstepsM⟩, hstepsM_le⟩ :=
    M.outputsFun (x, List.replicate (x.length ^ k + k) false)
  obtain ⟨m, hm_le, h7⟩ := iter_lC_active M.tm k M.inputAlphabet stepsM
    (initList M.tm (List.map M.inputAlphabet.invFun inpM))
    (List.map M.outputAlphabet.invFun (bitEncode (g (x, List.replicate (x.length ^ k + k) false))))
    hstepsM
  have h8 := step_dropHead M.tm k M.inputAlphabet
    (List.map M.outputAlphabet.invFun (bitEncode (g (x, List.replicate (x.length ^ k + k) false))))
  have htail : (List.map M.outputAlphabet.invFun
      (bitEncode (g (x, List.replicate (x.length ^ k + k) false)))).tail.tail.tail =
      List.map M.outputAlphabet.invFun
        (bitEncode (g (x, List.replicate (x.length ^ k + k) false)).tail) := by
    simp only [← List.map_tail, bitEncode_tail_drop3]
  rw [htail] at h8
  have hrun : (flip bind (N M.tm k M.inputAlphabet).step)^[
      1 + m + (inpM.reverse.length + 1) + (x.length ^ k + k + 1) +
      (x.length + 1) + 1 + stP + (x.length + 1)]
      (some (initList (N M.tm k M.inputAlphabet) (bitEncode x))) =
      some (haltList (N M.tm k M.inputAlphabet)
        (List.map M.outputAlphabet.invFun
          (bitEncode (g (x, List.replicate (x.length ^ k + k) false)).tail))) := by
    rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
      Function.iterate_add_apply, Function.iterate_one, h3, Function.iterate_add_apply, h4,
      Function.iterate_add_apply, h5, Function.iterate_add_apply, h6,
      Function.iterate_add_apply, h7, Function.iterate_one]
    exact h8
  refine ⟨_, ?_, hrun⟩
  set L := (bitEncode x).length with hLdef
  have hL : L = 3 * x.length := len_bitEncode_list x
  have hpow_le : x.length ^ k ≤ (L + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hpow1_le : (x.length + 1) ^ k ≤ (L + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hinpLen : inpM.length = 2 * L + 1 + 3 * (x.length ^ k + k) := by
    simp only [hinpM, List.length_append, length_delimit, len_bitEncode_list, List.length_replicate,
      hLdef]
  have hinpLeQ : inpM.length ≤ Q.eval L := by
    simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    omega
  have hm_bound : m ≤ M.time.eval (Q.eval L) :=
    le_trans hm_le (le_trans hstepsM_le (poly_eval_mono M.time hinpLeQ))
  have hstP_le : stP ≤ k * ((L + 1) ^ k * (2 * L + 4) + 2) := by
    have hmul1 : (x.length + 1) ^ k * (2 * x.length + 4) ≤ (L + 1) ^ k * (2 * L + 4) :=
      Nat.mul_le_mul hpow1_le (by omega)
    have hmul2 : k * ((x.length + 1) ^ k * (2 * x.length + 4) + 2) ≤
        k * ((L + 1) ^ k * (2 * L + 4) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hT : T.eval L =
      k * ((L + 1) ^ k * (2 * L + 4) + 2) + 4 * ((L + 1) ^ k + k) + 4 * L + 10 +
        M.time.eval (Q.eval L) := by
    simp only [T, eval_add, eval_mul, eval_pow, eval_C, eval_comp, eval_X, eval_one, eval_ofNat]
  rw [hT, List.length_reverse, hinpLen]
  omega
