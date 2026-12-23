import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R7

-- Step ComplexityTheory.NP_ne_coNP.R7.H3: undelimit-parsing verifier is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPneCoNPR7H3

private inductive Ph | px | pw | drainY | mv | failF | failT deriving DecidableEq

private instance : Fintype Ph :=
  ⟨{.px, .pw, .drainY, .mv, .failF, .failT}, by rintro (_ | _ | _ | _ | _ | _) <;> simp⟩

private abbrev G (M : FinTM2) : Bool ⊕ M.K → Type :=
  fun k => Sum.casesOn k (fun _ => Bool) M.Γ

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS M q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M q)
  | .load f q => .load (fun v => (f v.1, v.2)) (lS M q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS M q₁) (lS M q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .px =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v o => (v.1, o)) <|
         .pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.pop (.inl false) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2 == some true)
              (.pop (.inl false) (fun v _ => v) <|
               .pop (.inl false) (fun v _ => v) <|
               .pop (.inl false) (fun v o => (v.1, o)) <|
               .pop (.inl false) (fun v _ => v) <|
               .pop (.inl false) (fun v _ => v) <|
               .push (.inl true) (fun _ => true) <|
               .push (.inl true) (fun _ => true) <|
               .push (.inl true) (fun _ => true) <|
               .push (.inl true) (fun v => v.2.getD false) <|
               .push (.inl true) (fun _ => true) <|
               .push (.inl true) (fun _ => false) <|
               .load (fun v => (v.1, none)) <|
               .goto fun _ => .inr .px)
              (.load (fun v => (v.1, none)) <|
               .goto fun _ => .inr .failF))
           (.push (.inl true) (fun _ => false) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .pw))
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failF)
  | .inr .pw =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v o => (v.1, o)) <|
         .pop (.inl false) (fun v _ => v) <|
         .pop (.inl false) (fun v _ => v) <|
         .push (.inl true) (fun _ => true) <|
         .push (.inl true) (fun v => v.2.getD false) <|
         .push (.inl true) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pw)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainY)
  | .inr .drainY =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainY)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
  | .inr .mv =>
    .pop (.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inl M.main)
  | .inr .failF =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failF)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failT)
  | .inr .failT =>
    .pop (.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .failT)
        (.push (.inr M.k₁) (fun _ => eOut.symm false) <|
         .load (fun v => (v.1, none)) <| .halt)

private def N (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Bool ⊕ M.K
    k₀ := .inl false
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .px
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut }

private def mk (M : FinTM2) (i a : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i
  | .inl true => a
  | .inr k => S k

@[simp] private lemma ur (M : FinTM2) (i a : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (v : List (M.Γ k)) :
    update (mk M i a S) (.inr k) v = mk M i a (update S k v) := by
  funext j; rcases j with (_ | _) | j
  · rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (c : M.Cfg) : (N M eIn eOut).Cfg :=
  { l := c.l.map Sum.inl, var := (c.var, none), stk := mk M [] [] c.stk }

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lS M q) (v, none) (mk M [] [] S) = lC M eIn eOut (TM2.stepAux q v S) := by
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

private lemma iter_lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (n : ℕ) (oc : Option M.Cfg) :
    (flip bind (N M eIn eOut).step)^[n] (Option.map (lC M eIn eOut) oc) =
      Option.map (lC M eIn eOut) ((flip bind M.step)^[n] oc) := by
  induction n generalizing oc with
  | zero => rfl
  | succ n ih =>
    cases oc with
    | none => exact ih none
    | some c =>
      change (flip bind (N M eIn eOut).step)^[n] ((N M eIn eOut).step (lC M eIn eOut c)) =
        Option.map (lC M eIn eOut) ((flip bind M.step)^[n] (M.step c))
      have hst : (N M eIn eOut).step (lC M eIn eOut c) =
          Option.map (lC M eIn eOut) (M.step c) := by
        rcases c with ⟨_ | l, var, stk⟩
        · rfl
        · simp only [FinTM2.step, TM2.step, lC, Option.map_some, N, prg]
          exact congrArg some (stepAux_lS M eIn eOut (M.m l) var stk)
      rw [hst]
      exact ih (M.step c)

private lemma run_failT (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) :
    (flip bind (N M eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .failT), var := (M.initialState, none),
              stk := mk M [] a (fun _ => []) }) =
      some (haltList (N M eIn eOut) [eOut.symm false]) := by
  induction a with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | j
    · simp [mk, update]
    · simp [mk, update]
    · by_cases hj : j = M.k₁
      · subst hj; simp [mk, update]; try rfl
      · simp [mk, update, hj]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .failT), var := (M.initialState, none),
                stk := mk M [] (c :: cs) (fun _ => []) }) =
        some { l := some (.inr .failT), var := (M.initialState, none),
               stk := mk M [] cs (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_failF (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i a : List Bool) :
    (flip bind (N M eIn eOut).step)^[i.length + 1]
      (some { l := some (.inr .failF), var := (M.initialState, none),
              stk := mk M i a (fun _ => []) }) =
      some { l := some (.inr .failT), var := (M.initialState, none),
             stk := mk M [] a (fun _ => []) } := by
  induction i with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .failF), var := (M.initialState, none),
                stk := mk M (c :: cs) a (fun _ => []) }) =
        some { l := some (.inr .failF), var := (M.initialState, none),
               stk := mk M cs a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_drainY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i a : List Bool) :
    (flip bind (N M eIn eOut).step)^[i.length + 1]
      (some { l := some (.inr .drainY), var := (M.initialState, none),
              stk := mk M i a (fun _ => []) }) =
      some { l := some (.inr .mv), var := (M.initialState, none),
             stk := mk M [] a (fun _ => []) } := by
  induction i with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainY), var := (M.initialState, none),
                stk := mk M (c :: cs) a (fun _ => []) }) =
        some { l := some (.inr .drainY), var := (M.initialState, none),
               stk := mk M cs a (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_mv (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M eIn eOut).step)^[a.length + 1]
      (some { l := some (.inr .mv), var := (M.initialState, none),
              stk := mk M [] a (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] (update (fun _ => []) M.k₀ (a.reverse.map eIn.symm ++ t)) } := by
  induction a generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .mv), var := (M.initialState, none),
                stk := mk M [] (c :: cs) (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mv), var := (M.initialState, none),
               stk := mk M [] cs (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | j
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hj : j = M.k₀
        · subst hj; simp [mk, update]
        · simp [mk, update, hj]
    rw [h1, ih]
    simp

private lemma run_pw (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (w rest acc : List Bool) :
    (flip bind (N M eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .pw), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode w) ++ rest) acc (fun _ => []) }) =
      some { l := some (.inr .drainY), var := (M.initialState, none),
             stk := mk M rest ((bitEncode w).reverse ++ acc) (fun _ => []) } := by
  induction w generalizing acc with
  | nil =>
    have hbe : bitEncode ([] : List Bool) = [] := rfl
    rw [hbe]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, delimit, mk, List.nil_append, List.cons_append, List.head?, List.tail,
      List.reverse_nil, beq_iff_eq, cond]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | _ <;> simp [mk, update]
  | cons b ws ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (b :: ws) = true :: b :: false :: bitEncode ws := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .pw), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (b :: ws)) ++ rest) acc (fun _ => []) }) =
        some { l := some (.inr .pw), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode ws) ++ rest) (false :: b :: true :: acc)
                 (fun _ => []) } := by
      rw [hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    simp [hbe]

private lemma run_px_some (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x w rest acc : List Bool) :
    (flip bind (N M eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode (delimit x ++ w)) ++ rest) acc (fun _ => []) }) =
      some { l := some (.inr .pw), var := (M.initialState, none),
             stk := mk M (delimit (bitEncode w) ++ rest)
               ((delimit (bitEncode x)).reverse ++ acc) (fun _ => []) } := by
  induction x generalizing acc with
  | nil =>
    have hbe0 : bitEncode ([] : List Bool) = [] := rfl
    have hbe1 : bitEncode (false :: w) = true :: false :: false :: bitEncode w := rfl
    simp only [delimit, List.singleton_append, hbe1, hbe0]
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, Option.getD,
      beq_iff_eq, cond, List.reverse_cons, List.reverse_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _) | _ <;> simp [mk, update]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hbe : bitEncode (true :: b :: (delimit xs ++ w)) =
        true :: true :: false :: true :: b :: false :: bitEncode (delimit xs ++ w) := rfl
    have hbeX : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (delimit (b :: xs) ++ w)) ++ rest) acc
                  (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode (delimit xs ++ w)) ++ rest)
                 (false :: true :: b :: true :: true :: true :: acc) (fun _ => []) } := by
      simp only [delimit, List.cons_append, hbe]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    simp [hbeX, delimit]

private lemma run_px_none (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (z rest acc : List Bool) (hnone : undelimit z = none) :
    ∃ (steps : ℕ) (acc' : List Bool),
      steps ≤ z.length + 1 ∧ acc'.length ≤ 6 * z.length + acc.length ∧
      (flip bind (N M eIn eOut).step)^[steps]
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode z) ++ rest) acc (fun _ => []) }) =
        some { l := some (.inr .failF), var := (M.initialState, none),
               stk := mk M rest acc' (fun _ => []) } := by
  generalize hlen : z.length = n
  induction n using Nat.strong_induction_on generalizing z acc with
  | h n ih =>
    cases z with
    | nil =>
      refine ⟨1, acc, by simp, by simp, ?_⟩
      have hbe0 : bitEncode ([] : List Bool) = [] := rfl
      rw [hbe0]
      dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
        prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, beq_iff_eq, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _) | _ <;> simp [mk, update]
    | cons c zs =>
      cases c with
      | false => simp [undelimit] at hnone
      | true =>
        cases zs with
        | nil =>
          refine ⟨1, acc, by simp, by simp, ?_⟩
          have hbe1 : bitEncode [true] = [true, true, false] := rfl
          rw [hbe1]
          dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
            prg, TM2.stepAux, delimit, mk, List.cons_append, List.head?, List.tail, Option.getD,
            beq_iff_eq, cond]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
          rcases j with (_ | _) | _ <;> simp [mk, update]
        | cons b zs' =>
          have hnone' : undelimit zs' = none := by
            simp only [undelimit, Option.map_eq_none_iff] at hnone
            exact hnone
          have hbe : bitEncode (true :: b :: zs') =
              true :: true :: false :: true :: b :: false :: bitEncode zs' := rfl
          have h1 : flip bind (N M eIn eOut).step
              (some { l := some (.inr .px), var := (M.initialState, none),
                      stk := mk M (delimit (bitEncode (true :: b :: zs')) ++ rest) acc
                        (fun _ => []) }) =
              some { l := some (.inr .px), var := (M.initialState, none),
                     stk := mk M (delimit (bitEncode zs') ++ rest)
                       (false :: true :: b :: true :: true :: true :: acc) (fun _ => []) } := by
            rw [hbe]
            dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
              delimit, mk, List.cons_append, List.head?, List.tail, Option.getD, beq_iff_eq, cond]
            apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
            rcases j with (_ | _) | _ <;> simp [mk, update]
          obtain ⟨st, acc', hst, hacc, hrun⟩ :=
            ih zs'.length (by simp at hlen; omega) zs'
              (false :: true :: b :: true :: true :: true :: acc) hnone' rfl
          refine ⟨st + 1, acc', by simp at hlen ⊢; omega, by simp at hlen hacc ⊢; omega, ?_⟩
          rw [Function.iterate_succ_apply, h1]
          exact hrun

private lemma undelimit_eq_some_iff (z x w : List Bool) :
    undelimit z = some (x, w) → z = delimit x ++ w := by
  generalize hlen : z.length = n
  induction n using Nat.strong_induction_on generalizing z x w with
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
          obtain ⟨⟨x', w'⟩, hu, hpair⟩ := h
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          rw [ih zs'.length (by simp at hlen; omega) zs' x' w' rfl hu]
          rfl

private lemma lC_initList (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none),
       stk := mk M [] [] (update (fun _ => []) M.k₀ (l.map eIn.symm)) } :
      (N M eIn eOut).Cfg) =
      lC M eIn eOut (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext j; rcases j with (_ | _) | j
  · rfl
  · rfl
  · by_cases h : j = M.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma lC_haltList (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (out : List (M.Γ M.k₁)) :
    lC M eIn eOut (haltList M out) = haltList (N M eIn eOut) out := by
  simp only [haltList, lC, N, Option.map_none]
  congr 1; funext j; rcases j with (_ | _) | j
  · rfl
  · rfl
  · by_cases h : j = M.k₁
    · subst h; simp [mk]; try rfl
    · simp [mk, h]

private lemma len_bitEncode_list (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp [ih]; omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end OMA.NPneCoNPR7H3

open OMA.NPneCoNPR7H3 in
theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R7.H3 := by
  intro R ⟨M⟩
  refine ⟨{
    tm := N M.tm M.inputAlphabet M.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := 3 * X + 5 + M.time
    outputsFun := fun zy => ?_
  }⟩
  rcases zy with ⟨z, y⟩
  change TM2OutputsInTime (N M.tm M.inputAlphabet M.outputAlphabet)
    (List.map id (delimit (bitEncode z) ++ bitEncode y))
    (some (List.map M.outputAlphabet.invFun
      [match undelimit z with | none => false | some xw => R xw]))
    ((3 * X + 5 + M.time).eval (delimit (bitEncode z) ++ bitEncode y).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ (3 * X + 5 + M.time).eval (delimit (bitEncode z) ++ bitEncode y).length,
      (flip bind (N M.tm M.inputAlphabet M.outputAlphabet).step)^[n]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode y))) =
      some (haltList (N M.tm M.inputAlphabet M.outputAlphabet)
        (List.map M.outputAlphabet.invFun
          [match undelimit z with | none => false | some xw => R xw])) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  have hinit : initList (N M.tm M.inputAlphabet M.outputAlphabet)
      (delimit (bitEncode z) ++ bitEncode y) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (delimit (bitEncode z) ++ bitEncode y) [] (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext j; rcases j with (_ | _) | _ <;> rfl
  cases hu : undelimit z with
  | none =>
    obtain ⟨st, acc', hst, hacc, h1⟩ :=
      run_px_none M.tm M.inputAlphabet M.outputAlphabet z (bitEncode y) [] hu
    have h2 := run_failF M.tm M.inputAlphabet M.outputAlphabet (bitEncode y) acc'
    have h3 := run_failT M.tm M.inputAlphabet M.outputAlphabet acc'
    have hrun : (flip bind (N M.tm M.inputAlphabet M.outputAlphabet).step)^[
        (acc'.length + 1) + ((bitEncode y).length + 1) + st]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode y))) =
        some (haltList (N M.tm M.inputAlphabet M.outputAlphabet)
          (List.map M.outputAlphabet.invFun [false])) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2]
      exact h3
    refine ⟨_, ?_, hrun⟩
    have hE : (delimit (bitEncode z) ++ bitEncode y).length =
        6 * z.length + 1 + 3 * y.length := by
      simp [length_delimit, len_bitEncode_list]; omega
    have hY : (bitEncode y).length = 3 * y.length := len_bitEncode_list y
    simp only [List.length_nil, add_zero] at hacc
    simp only [eval_add, eval_mul, eval_ofNat, eval_X]
    omega
  | some xw =>
    rcases xw with ⟨x, w⟩
    have hz : z = delimit x ++ w := undelimit_eq_some_iff z x w hu
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun (x, w)
    have h1 := run_px_some M.tm M.inputAlphabet M.outputAlphabet x w (bitEncode y) []
    simp only [List.append_nil] at h1
    have h2 := run_pw M.tm M.inputAlphabet M.outputAlphabet w (bitEncode y)
      (delimit (bitEncode x)).reverse
    have hrev : (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse =
        (delimit (bitEncode x) ++ bitEncode w).reverse := by
      rw [List.reverse_append]
    rw [hrev] at h2
    have h3 := run_drainY M.tm M.inputAlphabet M.outputAlphabet (bitEncode y)
      (delimit (bitEncode x) ++ bitEncode w).reverse
    have h4 := run_mv M.tm M.inputAlphabet M.outputAlphabet
      (delimit (bitEncode x) ++ bitEncode w).reverse []
    have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
      funext j; by_cases h : j = M.tm.k₀
      · subst h; simp [update]
      · simp [update, h]
    rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h4
    have h5 := iter_lC M.tm M.inputAlphabet M.outputAlphabet k
      (some (initList M.tm (List.map M.inputAlphabet.invFun
        (delimit (bitEncode x) ++ bitEncode w))))
    have hrun : (flip bind (N M.tm M.inputAlphabet M.outputAlphabet).step)^[
        k + ((delimit (bitEncode x) ++ bitEncode w).reverse.length + 1) +
        ((bitEncode y).length + 1) + (w.length + 1) + (x.length + 1)]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet)
          (delimit (bitEncode z) ++ bitEncode y))) =
        some (haltList (N M.tm M.inputAlphabet M.outputAlphabet)
          (List.map M.outputAlphabet.invFun [R (x, w)])) := by
      rw [hinit, hz, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3, Function.iterate_add_apply, h4]
      change (flip bind (N M.tm M.inputAlphabet M.outputAlphabet).step)^[k]
        (Option.map (lC M.tm M.inputAlphabet M.outputAlphabet) (some _)) = _
      exact h5.trans ((congrArg (Option.map (lC M.tm M.inputAlphabet M.outputAlphabet)) hk).trans
        (congrArg some (lC_haltList M.tm M.inputAlphabet M.outputAlphabet _)))
    refine ⟨_, ?_, hrun⟩
    have hE : (delimit (bitEncode z) ++ bitEncode y).length =
        6 * z.length + 1 + 3 * y.length := by
      simp [length_delimit, len_bitEncode_list]; omega
    have hZ : z.length = 2 * x.length + 1 + w.length := by
      rw [hz]; simp [length_delimit]
    have hXW : (delimit (bitEncode x) ++ bitEncode w).length =
        6 * x.length + 1 + 3 * w.length := by
      simp [length_delimit, len_bitEncode_list]; omega
    have hY : (bitEncode y).length = 3 * y.length := len_bitEncode_list y
    have hk_le : k ≤ M.time.eval (delimit (bitEncode x) ++ bitEncode w).length := hkl
    have hmono : M.time.eval (delimit (bitEncode x) ++ bitEncode w).length ≤
        M.time.eval (delimit (bitEncode z) ++ bitEncode y).length :=
      poly_eval_mono M.time (by omega)
    simp only [List.length_reverse, eval_add, eval_mul, eval_ofNat, eval_X]
    omega
