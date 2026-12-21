import OMAReductions.R_ComplexityTheory_P_ne_NP_R16

-- Step ComplexityTheory.P_ne_NP.R11.H3: Exponential padding + polytime decider is in EXP
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR16H2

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

private lemma bitEncode_append (a b : List Bool) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change true :: c :: false :: bitEncode (cs ++ b) =
      true :: c :: false :: (bitEncode cs ++ bitEncode b)
    rw [ih]

private inductive Aux
  | inp | dBuf | nStk | mStk | pad | tmp | nTmp
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .dBuf, .nStk, .mStk, .pad, .tmp, .nTmp},
    by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph (p : Polynomial ℕ)
  | pX
  | hAdd (j : Fin (p.natDegree + 1))
  | hMulMove (j : Fin p.natDegree)
  | hMulOuter (j : Fin p.natDegree)
  | hMulCopy (j : Fin p.natDegree)
  | hMulRest (j : Fin p.natDegree)
  | drainN | expInit | expLoop | expMove | expDbl | encPad | encDelimit
  deriving DecidableEq

private def phEquiv (p : Polynomial ℕ) :
    Ph p ≃ Fin 8 ⊕ Fin (p.natDegree + 1) ⊕ (Fin 4 × Fin p.natDegree) where
  toFun
    | .pX => .inl 0 | .drainN => .inl 1 | .expInit => .inl 2 | .expLoop => .inl 3
    | .expMove => .inl 4 | .expDbl => .inl 5 | .encPad => .inl 6 | .encDelimit => .inl 7
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (0, j)) | .hMulOuter j => .inr (.inr (1, j))
    | .hMulCopy j => .inr (.inr (2, j)) | .hMulRest j => .inr (.inr (3, j))
  invFun
    | .inl ⟨0, _⟩ => .pX | .inl ⟨1, _⟩ => .drainN | .inl ⟨2, _⟩ => .expInit
    | .inl ⟨3, _⟩ => .expLoop | .inl ⟨4, _⟩ => .expMove | .inl ⟨5, _⟩ => .expDbl
    | .inl ⟨6, _⟩ => .encPad | .inl ⟨7, _⟩ => .encDelimit
    | .inl ⟨_ + 8, h⟩ => absurd h (by omega)
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (⟨0, _⟩, j)) => .hMulMove j | .inr (.inr (⟨1, _⟩, j)) => .hMulOuter j
    | .inr (.inr (⟨2, _⟩, j)) => .hMulCopy j | .inr (.inr (⟨3, _⟩, j)) => .hMulRest j
    | .inr (.inr (⟨_ + 4, h⟩, _)) => absurd h (by omega)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (i | j | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl

private instance (p : Polynomial ℕ) : Fintype (Ph p) := Fintype.ofEquiv _ (phEquiv p).symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) (p : Polynomial ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M p s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M p s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M p s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M p s₁) (lS M p s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def pushManyM (M : FinTM2) (p : Polynomial ℕ) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | 0, s => s
  | n + 1, s => .push (.inl .mStk) (fun _ => true) (pushManyM M p n s)

private def prg (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) :
    M.Λ ⊕ Ph p → TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool)
  | .inl l => lS M p (M.m l)
  | .inr .pX =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .dBuf) (fun _ => true) <|
         .push (.inl .dBuf) (fun v => v.2.getD false) <|
         .push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pX)
        (.push (.inl .dBuf) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩))
  | .inr (.hAdd j) =>
    pushManyM M p (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        .goto fun _ => .inr (.hMulMove ⟨j.val, h⟩)
      else
        .goto fun _ => .inr .drainN
  | .inr (.hMulMove j) =>
    .pop (.inl .mStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulMove j))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hMulOuter j))
  | .inr (.hMulOuter j) =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
  | .inr (.hMulCopy j) =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .mStk) (fun _ => true) <|
         .push (.inl .nTmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulCopy j))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
    .pop (.inl .nTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .nStk) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr (.hMulRest j))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr (.hMulOuter j))
  | .inr .drainN =>
    .pop (.inl .nStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainN)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .expInit)
  | .inr .expInit =>
    .push (.inl .pad) (fun _ => true) <|
      .load (fun v => (v.1, none)) <|
      .goto fun _ => .inr .expLoop
  | .inr .expLoop =>
    .pop (.inl .mStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .expMove)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .encPad)
  | .inr .expMove =>
    .pop (.inl .pad) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .expMove)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .expDbl)
  | .inr .expDbl =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .pad) (fun _ => true) <|
         .push (.inl .pad) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .expDbl)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .expLoop)
  | .inr .encPad =>
    .pop (.inl .pad) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encPad)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .encDelimit)
  | .inr .encDelimit =>
    .pop (.inl .dBuf) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun _ => eIn.symm false) <|
         .push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .push (.inr M.k₀) (fun _ => eIn.symm true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .encDelimit)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inl M.main)

private def N (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph p
    main := .inr .pX
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M p eIn }

private def mk (M : FinTM2) (i d n m pd t nt : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) :
    ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i | .inl .dBuf => d | .inl .nStk => n | .inl .mStk => m
  | .inl .pad => pd | .inl .tmp => t | .inl .nTmp => nt | .inr k => ms k

private def lC (M : FinTM2) (p : Polynomial ℕ) (cfg : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool) :=
  { l := cfg.l.map Sum.inl
    var := (cfg.var, none)
    stk := mk M [] [] [] [] [] [] [] cfg.stk }

private lemma stepAux_lS (M : FinTM2) (p : Polynomial ℕ) (stmt : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)),
      TM2.stepAux (lS M p stmt) (v, none) (mk M [] [] [] [] [] [] [] S) =
        lC M p (TM2.stepAux stmt v S) := by
  induction stmt with
  | push k f s ih =>
    intro v S; dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] [] [] [] [] [] [] S) (.inr k) (f v :: S k) =
        mk M [] [] [] [] [] [] [] (update S k (f v :: S k)) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _) | x
      all_goals try simp [mk, update]
      by_cases hx : x = k
      · subst hx; simp [mk, update]
      · simp [mk, update, hx]
    rw [hstk]; exact ih v (update S k (f v :: S k))
  | peek k f s ih => intro v S; dsimp only [lS, TM2.stepAux, mk]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    intro v S; dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] [] [] [] [] [] [] S) (.inr k) (S k).tail =
        mk M [] [] [] [] [] [] [] (update S k (S k).tail) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _) | x
      all_goals try simp [mk, update]
      by_cases hx : x = k
      · subst hx; simp [mk, update]
      · simp [mk, update, hx]
    rw [hstk]; exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f s ih => intro v S; dsimp only [lS, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    intro v S; dsimp only [lS, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private lemma iter_lC (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (steps : ℕ) :
    ∀ (cfg cfg' : TM2.Cfg M.Γ M.Λ M.σ),
      (flip bind M.step)^[steps] (some cfg) = some cfg' →
      (flip bind (N M p eIn).step)^[steps] (some (lC M p cfg)) = some (lC M p cfg') := by
  induction steps with
  | zero => intro cfg cfg' h; simp only [Function.iterate_zero_apply] at h ⊢; cases h; rfl
  | succ s ih =>
    intro cfg cfg' h; rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨cl, cv, cstk⟩
    cases cl with
    | none =>
      have hnone : flip bind M.step (some ⟨none, cv, cstk⟩) = none := rfl
      erw [hnone] at h
      have hnone2 : ∀ k, (flip bind M.step)^[k] none = none := by
        intro k; induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone2] at h; cases h
    | some lbl =>
      have hstepM : flip bind M.step (some ⟨some lbl, cv, cstk⟩) = some (TM2.stepAux (M.m lbl) cv cstk) := rfl
      have hstepN : flip bind (N M p eIn).step (some (lC M p ⟨some lbl, cv, cstk⟩)) =
          some (lC M p (TM2.stepAux (M.m lbl) cv cstk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg, Option.map]
        exact congrArg some (stepAux_lS M p (M.m lbl) cv cstk)
      rw [hstepM] at h; rw [hstepN]; exact ih _ cfg' h

private lemma stepAux_pushManyM (M : FinTM2) (p : Polynomial ℕ) (k : ℕ)
    (stmt : TM2.Stmt (G M) (M.Λ ⊕ Ph p) (M.σ × Option Bool))
    (v : M.σ × Option Bool) (i d n m pd t nt : List Bool) (ms : ∀ s : M.K, List (M.Γ s)) :
    TM2.stepAux (pushManyM M p k stmt) v (mk M i d n m pd t nt ms) =
    TM2.stepAux stmt v (mk M i d n (List.replicate k true ++ m) pd t nt ms) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    dsimp only [pushManyM, TM2.stepAux]
    have hupd : update (mk M i d n m pd t nt ms) (.inl .mStk)
        (true :: mk M i d n m pd t nt ms (.inl .mStk)) =
        mk M i d n (true :: m) pd t nt ms := by
      funext s; rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hupd, ih (true :: m)]
    congr 1; funext s; rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, List.replicate_succ']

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
    rw [show p.natDegree + 1 - (k + 1) = p.natDegree - k by omega]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show p.natDegree + 1 - k + i = p.natDegree - k + (i + 1) by omega, pow_succ, mul_assoc]

private lemma horner_eval (p : Polynomial ℕ) (n : ℕ) :
    horner p n (p.natDegree + 1) = p.eval n := by
  rw [horner_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show p.natDegree + 1 - (p.natDegree + 1) + i = i by omega]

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

private lemma run_pX (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) :
    ∀ (x d : List Bool) (n : ℕ),
      (flip bind (N M p eIn).step)^[x.length + 1]
        (some { l := some (.inr .pX), var := (M.initialState, none),
                stk := mk M (bitEncode x) d (List.replicate n true) [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hAdd ⟨0, Nat.zero_lt_succ _⟩)), var := (M.initialState, none),
               stk := mk M [] ((delimit x).reverse ++ d) (List.replicate (n + x.length) true) [] [] [] [] (fun _ => []) } := by
  intro x; induction x with
  | nil =>
    intro d n
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp only [Nat.add_zero]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    have hd : (delimit ([] : List Bool)).reverse = [false] := rfl
    rw [hnil, hd]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.head?_nil, List.tail_nil, beq_iff_eq, reduceCtorEq, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b xs ih =>
    intro d n; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hcons : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .pX), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: xs)) d (List.replicate n true) [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pX), var := (M.initialState, none),
               stk := mk M (bitEncode xs) (b :: true :: d) (List.replicate (n + 1) true) [] [] [] [] (fun _ => []) } := by
      rw [hcons]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, beq_self_eq_true, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (b :: true :: d) (n + 1)]
    congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    · simp [mk, delimit, List.reverse_cons, List.append_assoc]
    · simp only [mk]; congr 1; omega

private lemma run_hMulMove (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin p.natDegree) (d : List Bool) (n : ℕ) :
    ∀ k t : ℕ,
      (flip bind (N M p eIn).step)^[k + 1]
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate k true) [] (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) [] [] (List.replicate (k + t) true) [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro t; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate (k + 1) true) [] (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) (List.replicate k true) [] (List.replicate (t + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_hMulCopy (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin p.natDegree) (d : List Bool) (t : ℕ) :
    ∀ n m nt : ℕ,
      (flip bind (N M p eIn).step)^[n + 1]
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
               stk := mk M [] d [] (List.replicate (n + m) true) [] (List.replicate t true) (List.replicate (n + nt) true) (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    intro m nt; rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ n ih =>
    intro m nt; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate (n + 1) true) (List.replicate m true) [] (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) (List.replicate (m + 1) true) [] (List.replicate t true) (List.replicate (nt + 1) true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (m + 1) (nt + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    · simp only [mk]; congr 1; omega
    · simp only [mk]; congr 1; omega

private lemma run_hMulRest (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin p.natDegree) (d : List Bool) (m t : ℕ) :
    ∀ nt n : ℕ,
      (flip bind (N M p eIn).step)^[nt + 1]
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate t true) (List.replicate nt true) (fun _ => []) }) =
        some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate (nt + n) true) (List.replicate m true) [] (List.replicate t true) [] (fun _ => []) } := by
  intro nt; induction nt with
  | zero =>
    intro n; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ nt ih =>
    intro n; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate t true) (List.replicate (nt + 1) true) (fun _ => []) }) =
        some { l := some (.inr (.hMulRest j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate (n + 1) true) (List.replicate m true) [] (List.replicate t true) (List.replicate nt true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (n + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_hMulOuter (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (j : Fin p.natDegree) (d : List Bool) (n : ℕ) :
    ∀ t m : ℕ,
      (flip bind (N M p eIn).step)^[t * (2 * n + 3) + 1]
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr (.hAdd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) (List.replicate (t * n + m) true) [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro m; simp only [Nat.zero_mul, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ t ih =>
    intro m
    have hsplit : (t + 1) * (2 * n + 3) + 1 = (t * (2 * n + 3) + 1) + (n + 1) + (n + 1) + 1 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr (.hMulOuter j)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate (t + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr (.hMulCopy j)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) (List.replicate m true) [] (List.replicate t true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, Function.iterate_add_apply]
    have hc := run_hMulCopy M p eIn j d t n m 0
    simp only [List.replicate_zero, Nat.add_zero] at hc
    rw [hc, Function.iterate_add_apply]
    have hr := run_hMulRest M p eIn j d (n + m) t n 0
    simp only [List.replicate_zero, Nat.add_zero] at hr
    rw [hr, ih (n + m)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; ring

private lemma run_horner (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (d : List Bool) (n : ℕ) :
    ∀ r ≤ p.natDegree,
      ∃ sH ≤ (r + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        (flip bind (N M p eIn).step)^[sH]
          (some { l := some (.inr (.hAdd ⟨p.natDegree - r, by omega⟩)), var := (M.initialState, none),
                  stk := mk M [] d (List.replicate n true)
                    (List.replicate (horner p n (p.natDegree - r) * n) true) [] [] [] (fun _ => []) }) =
          some { l := some (.inr .drainN), var := (M.initialState, none),
                 stk := mk M [] d (List.replicate n true) (List.replicate (p.eval n) true) [] [] [] (fun _ => []) } := by
  intro r; induction r with
  | zero =>
    intro _; refine ⟨1, by omega, ?_⟩
    have hcoeff : p.coeff 0 + horner p n p.natDegree * n = p.eval n := by
      rw [← horner_eval p n, horner, Nat.sub_self, Nat.add_comm]
    rw [Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, Nat.sub_zero]
    apply congrArg some
    erw [stepAux_pushManyM]
    simp only [lt_self_iff_false, ↓reduceDIte, TM2.stepAux]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; rw [← List.replicate_add, Nat.sub_self, hcoeff]
  | succ r ih =>
    intro hr
    set k := p.natDegree - (r + 1)
    have hklt : k < p.natDegree := by omega
    have hk1 : k + 1 = p.natDegree - r := by omega
    set v := horner p n (k + 1)
    have hv_eq : p.coeff (p.natDegree - k) + horner p n k * n = v := by
      change p.coeff (p.natDegree - k) + horner p n k * n = horner p n k * n + p.coeff (p.natDegree - k)
      omega
    have hv_le : v ≤ p.eval (n + 1) := horner_le_eval_succ p n (k + 1) (by omega)
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr (.hAdd ⟨k, by omega⟩)), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) (List.replicate (horner p n k * n) true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr (.hMulMove ⟨k, hklt⟩)), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) (List.replicate v true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg]
      apply congrArg some
      erw [stepAux_pushManyM]
      simp only [hklt, ↓reduceDIte, TM2.stepAux]
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _
      all_goals try rfl
      simp only [mk]; rw [← List.replicate_add, hv_eq]
    have h2 := run_hMulMove M p eIn ⟨k, hklt⟩ d n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h2
    have h3 := run_hMulOuter M p eIn ⟨k, hklt⟩ d n v 0
    simp only [List.replicate_zero, Nat.add_zero] at h3
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (by omega)
    refine ⟨sRest + (v * (2 * n + 3) + 1) + (v + 1) + 1, ?_, ?_⟩
    · have hv_mul : v * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) := Nat.mul_le_mul_right _ hv_le
      nlinarith
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, h2, Function.iterate_add_apply, h3]
      have hfin : (⟨k + 1, Nat.succ_lt_succ hklt⟩ : Fin (p.natDegree + 1)) =
          ⟨p.natDegree - r, by omega⟩ := Fin.ext hk1
      rw [hfin]; simpa [v, hk1] using hrunRest

private lemma run_drainN (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (d m : List Bool) :
    ∀ n : ℕ,
      (flip bind (N M p eIn).step)^[n + 1]
        (some { l := some (.inr .drainN), var := (M.initialState, none),
                stk := mk M [] d (List.replicate n true) m [] [] [] (fun _ => []) }) =
        some { l := some (.inr .expInit), var := (M.initialState, none),
               stk := mk M [] d [] m [] [] [] (fun _ => []) } := by
  intro n; induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ n ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .drainN), var := (M.initialState, none),
                stk := mk M [] d (List.replicate (n + 1) true) m [] [] [] (fun _ => []) }) =
        some { l := some (.inr .drainN), var := (M.initialState, none),
               stk := mk M [] d (List.replicate n true) m [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_expMove (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (d m : List Bool) :
    ∀ pd t : ℕ,
      (flip bind (N M p eIn).step)^[pd + 1]
        (some { l := some (.inr .expMove), var := (M.initialState, none),
                stk := mk M [] d [] m (List.replicate pd true) (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr .expDbl), var := (M.initialState, none),
               stk := mk M [] d [] m [] (List.replicate (pd + t) true) [] (fun _ => []) } := by
  intro pd; induction pd with
  | zero =>
    intro t; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ pd ih =>
    intro t; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .expMove), var := (M.initialState, none),
                stk := mk M [] d [] m (List.replicate (pd + 1) true) (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr .expMove), var := (M.initialState, none),
               stk := mk M [] d [] m (List.replicate pd true) (List.replicate (t + 1) true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_expDbl (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool)
    (d m : List Bool) :
    ∀ t pd : ℕ,
      (flip bind (N M p eIn).step)^[t + 1]
        (some { l := some (.inr .expDbl), var := (M.initialState, none),
                stk := mk M [] d [] m (List.replicate pd true) (List.replicate t true) [] (fun _ => []) }) =
        some { l := some (.inr .expLoop), var := (M.initialState, none),
               stk := mk M [] d [] m (List.replicate (2 * t + pd) true) [] [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro pd; rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ t ih =>
    intro pd; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .expDbl), var := (M.initialState, none),
                stk := mk M [] d [] m (List.replicate pd true) (List.replicate (t + 1) true) [] (fun _ => []) }) =
        some { l := some (.inr .expDbl), var := (M.initialState, none),
               stk := mk M [] d [] m (List.replicate (pd + 2) true) (List.replicate t true) [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (pd + 2)]; congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals try rfl
    simp only [mk]; congr 1; omega

private lemma run_expLoop (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (d : List Bool) :
    ∀ m pd : ℕ,
      ∃ sE, sE + 2 * pd ≤ 2 * (pd * 2 ^ m) + 3 * m + 1 ∧
        (flip bind (N M p eIn).step)^[sE]
          (some { l := some (.inr .expLoop), var := (M.initialState, none),
                  stk := mk M [] d [] (List.replicate m true) (List.replicate pd true) [] [] (fun _ => []) }) =
          some { l := some (.inr .encPad), var := (M.initialState, none),
                 stk := mk M [] d [] [] (List.replicate (pd * 2 ^ m) true) [] [] (fun _ => []) } := by
  intro m; induction m with
  | zero =>
    intro pd; refine ⟨1, by simp; omega, ?_⟩
    rw [Function.iterate_one, pow_zero, Nat.mul_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ m ih =>
    intro pd
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .expLoop), var := (M.initialState, none),
                stk := mk M [] d [] (List.replicate (m + 1) true) (List.replicate pd true) [] [] (fun _ => []) }) =
        some { l := some (.inr .expMove), var := (M.initialState, none),
               stk := mk M [] d [] (List.replicate m true) (List.replicate pd true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have hm := run_expMove M p eIn d (List.replicate m true) pd 0
    simp only [List.replicate_zero, Nat.add_zero] at hm
    have hd := run_expDbl M p eIn d (List.replicate m true) pd 0
    simp only [List.replicate_zero, Nat.add_zero] at hd
    obtain ⟨sR, hsR, hrunR⟩ := ih (2 * pd)
    refine ⟨sR + (pd + 1) + (pd + 1) + 1, ?_, ?_⟩
    · have hpow : 2 * pd * 2 ^ m = pd * 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [hpow] at hsR
      omega
    · rw [Function.iterate_add_apply, Function.iterate_one, h1,
        Function.iterate_add_apply, hm, Function.iterate_add_apply, hd, hrunR]
      congr 1; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _
      all_goals try rfl
      simp only [mk]; congr 1; rw [pow_succ]; ring

private lemma run_encPad (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (d : List Bool) :
    ∀ (k : ℕ) (dst : List (M.Γ M.k₀)),
      (flip bind (N M p eIn).step)^[k + 1]
        (some { l := some (.inr .encPad), var := (M.initialState, none),
                stk := mk M [] d [] [] (List.replicate k true) [] []
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encDelimit), var := (M.initialState, none),
               stk := mk M [] d [] [] [] [] []
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   ((bitEncode (List.replicate k true)).map eIn.symm ++ dst)) } := by
  intro k; induction k with
  | zero =>
    intro dst; rw [Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode (List.replicate 0 true) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro dst; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .encPad), var := (M.initialState, none),
                stk := mk M [] d [] [] (List.replicate (k + 1) true) [] []
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encPad), var := (M.initialState, none),
               stk := mk M [] d [] [] (List.replicate k true) [] []
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm true :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
      all_goals try simp [mk, update]
      by_cases hs : s = M.k₀
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
    rw [h1, ih]
    have hrep : bitEncode (List.replicate (k + 1) true) =
        bitEncode (List.replicate k true) ++ [true, true, false] := by
      clear ih h1
      induction k with
      | zero => rfl
      | succ n ihn =>
        change true :: true :: false :: bitEncode (List.replicate (n + 1) true) =
          true :: true :: false :: (bitEncode (List.replicate n true) ++ [true, true, false])
        rw [ihn]
    rw [hrep, List.map_append]; simp [List.append_assoc]

private lemma run_encDelimit (M : FinTM2) (p : Polynomial ℕ) (eIn : M.Γ M.k₀ ≃ Bool) :
    ∀ (l : List Bool) (dst : List (M.Γ M.k₀)),
      (flip bind (N M p eIn).step)^[l.length + 1]
        (some { l := some (.inr .encDelimit), var := (M.initialState, none),
                stk := mk M [] l.reverse [] [] [] [] []
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inl M.main), var := (M.initialState, none),
               stk := mk M [] [] [] [] [] [] []
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ ((bitEncode l).map eIn.symm ++ dst)) } := by
  intro l; induction l using List.reverseRecOn with
  | nil =>
    intro dst; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      List.reverse_nil, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | append_singleton ls b ih =>
    intro dst; rw [List.length_append, List.length_singleton, Nat.add_right_comm, Function.iterate_succ_apply]
    have hrev : (ls ++ [b]).reverse = b :: ls.reverse := by simp
    have h1 : flip bind (N M p eIn).step
        (some { l := some (.inr .encDelimit), var := (M.initialState, none),
                stk := mk M [] (b :: ls.reverse) [] [] [] [] []
                  (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀ dst) }) =
        some { l := some (.inr .encDelimit), var := (M.initialState, none),
               stk := mk M [] ls.reverse [] [] [] [] []
                 (update (fun s : M.K => ([] : List (M.Γ s))) M.k₀
                   (eIn.symm true :: eIn.symm b :: eIn.symm false :: dst)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
      all_goals try simp [mk, update]
      by_cases hs : s = M.k₀
      · subst hs; simp [mk, update]
      · simp [mk, update, hs]
    rw [hrev, h1, ih]
    have hbe : bitEncode (ls ++ [b]) = bitEncode ls ++ [true, b, false] := by
      clear ih h1 hrev
      induction ls with
      | nil => rfl
      | cons a as iha =>
        change true :: a :: false :: bitEncode (as ++ [b]) = true :: a :: false :: (bitEncode as ++ [true, b, false])
        rw [iha]
    rw [hbe, List.map_append]; simp [List.append_assoc]

private lemma poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma poly_le_pow (r : Polynomial ℕ) (x : ℕ) :
    r.eval x ≤ (r.eval 1 + 1) * (x + 1) ^ r.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * x ^ i ≤
      ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * (x + 1) ^ r.natDegree := by
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ x) i)
      (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [← Finset.sum_mul] at h1
  have hsum : ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i = r.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]; simp
  rw [hsum] at h1
  exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_succ _))

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

end OMA.PneNPR16H2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16.H2 := by
  intro c D hD
  obtain ⟨M⟩ := hD
  let p : Polynomial ℕ := Polynomial.C c * Polynomial.X + Polynomial.C c
  let M' := OMA.PneNPR16H2.N M.tm p M.inputAlphabet
  let d := M.time.natDegree
  let K := M.time.eval 1 + 1
  let A := d * (c + 1) + c + 2
  let B := d * (2 * c + 4) + K + (p.natDegree + 1) * (18 * c + 3) + 2 * c + 15
  let C := max A B
  let timeFn : ℕ → ℕ := fun n => 2 ^ (C * n + C)
  refine ⟨C, {
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := timeFn
    outputsFun := fun x => ?_
  }, fun _ => le_rfl⟩
  set n := x.length
  set m := c * n + c
  have hm_eq : p.eval n = m := by simp [p, m]
  set y := delimit x ++ List.replicate (2 ^ m) true
  have hL : (bitEncode x).length = 3 * n := OMA.PneNPR16H2.len_bitEncode_list x
  have h_ex : ∃ s ≤ timeFn (bitEncode x).length,
      (flip bind M'.step)^[s] (some (initList M' (bitEncode x))) =
        some (haltList M' [M.outputAlphabet.symm (D y)]) := by
    have hinit : initList M' (bitEncode x) =
        { l := some (.inr .pX), var := (M.tm.initialState, none),
          stk := OMA.PneNPR16H2.mk M.tm (bitEncode x) [] [] [] [] [] [] (fun _ => []) } := by
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> rfl
    have hpx := OMA.PneNPR16H2.run_pX M.tm p M.inputAlphabet x [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hpx
    obtain ⟨sH, hsH, hrunH⟩ := OMA.PneNPR16H2.run_horner M.tm p M.inputAlphabet (delimit x).reverse n p.natDegree le_rfl
    have hfin0 : (⟨p.natDegree - p.natDegree, by omega⟩ : Fin (p.natDegree + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (Nat.sub_self _)
    rw [hfin0] at hrunH
    simp only [Nat.sub_self, OMA.PneNPR16H2.horner, Nat.zero_mul, List.replicate_zero] at hrunH
    rw [hm_eq] at hrunH
    have hdn := OMA.PneNPR16H2.run_drainN M.tm p M.inputAlphabet (delimit x).reverse (List.replicate m true) n
    have hei : flip bind M'.step
        (some { l := some (.inr .expInit), var := (M.tm.initialState, none),
                stk := OMA.PneNPR16H2.mk M.tm [] (delimit x).reverse [] (List.replicate m true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .expLoop), var := (M.tm.initialState, none),
               stk := OMA.PneNPR16H2.mk M.tm [] (delimit x).reverse [] (List.replicate m true) (List.replicate 1 true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, M', OMA.PneNPR16H2.N,
        OMA.PneNPR16H2.prg, TM2.stepAux, OMA.PneNPR16H2.mk]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [OMA.PneNPR16H2.mk, update]
    obtain ⟨sE, hsE, hrunE⟩ := OMA.PneNPR16H2.run_expLoop M.tm p M.inputAlphabet (delimit x).reverse m 1
    simp only [Nat.one_mul] at hsE hrunE
    have hupd0 : update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀ [] = fun _ => [] := by
      funext s; by_cases hs : s = M.tm.k₀
      · subst hs; simp [update]
      · simp [update, hs]
    have hep := OMA.PneNPR16H2.run_encPad M.tm p M.inputAlphabet (delimit x).reverse (2 ^ m) []
    rw [hupd0] at hep; simp only [List.append_nil] at hep
    have hed := OMA.PneNPR16H2.run_encDelimit M.tm p M.inputAlphabet (delimit x)
      ((bitEncode (List.replicate (2 ^ m) true)).map M.inputAlphabet.symm)
    have hy_enc : (bitEncode (delimit x)).map M.inputAlphabet.symm ++
        (bitEncode (List.replicate (2 ^ m) true)).map M.inputAlphabet.symm =
        (bitEncode y).map M.inputAlphabet.symm := by
      rw [← List.map_append, ← OMA.PneNPR16H2.bitEncode_append]
    rw [hy_enc] at hed
    obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun y
    change sM ≤ M.time.eval (bitEncode y).length at hsM
    have hrunMN := OMA.PneNPR16H2.iter_lC M.tm p M.inputAlphabet sM _ _ hrunM
    have hinitM :
        ({ l := some (.inl M.tm.main), var := (M.tm.initialState, none),
           stk := OMA.PneNPR16H2.mk M.tm [] [] [] [] [] [] []
             (update (fun s : M.tm.K => ([] : List (M.tm.Γ s))) M.tm.k₀ ((bitEncode y).map M.inputAlphabet.symm)) } :
          TM2.Cfg (OMA.PneNPR16H2.G M.tm) (M.tm.Λ ⊕ OMA.PneNPR16H2.Ph p) (M.tm.σ × Option Bool)) =
        OMA.PneNPR16H2.lC M.tm p (initList M.tm ((bitEncode y).map M.inputAlphabet.invFun)) := by
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
      all_goals try rfl
      by_cases hs : s = M.tm.k₀
      · subst hs; simp [OMA.PneNPR16H2.mk, update, initList]
      · simp [OMA.PneNPR16H2.mk, update, initList, hs]
    have hhaltM :
        OMA.PneNPR16H2.lC M.tm p (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (D y)))) =
        haltList M' [M.outputAlphabet.symm (D y)] := by
      apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
      all_goals try simp [OMA.PneNPR16H2.mk, haltList, M', OMA.PneNPR16H2.N]
      by_cases hs : s = M.tm.k₁
      · subst hs; simp [OMA.PneNPR16H2.mk, haltList, M', OMA.PneNPR16H2.N]; rfl
      · simp [OMA.PneNPR16H2.mk, haltList, hs, M', OMA.PneNPR16H2.N]
    refine ⟨sM + ((delimit x).length + 1) + (2 ^ m + 1) + sE + 1 + (n + 1) + sH + (n + 1), ?_, ?_⟩
    · set L := (bitEncode x).length
      have hnL : n ≤ L := by omega
      have hm_le : m ≤ c * L + c := by
        dsimp only [m]; exact Nat.add_le_add_right (Nat.mul_le_mul_left c hnL) c
      have hp1_le : p.eval (n + 1) ≤ c * L + 2 * c := by
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        nlinarith
      have hy_len : (bitEncode y).length + 1 ≤ 2 ^ ((c + 1) * L + 2 * c + 4) := by
        rw [OMA.PneNPR16H2.len_bitEncode_list, List.length_append, OMA.PneNPR16H2.len_delimit, List.length_replicate]
        have h1 : 2 ^ m ≤ 2 ^ ((c + 1) * L + 2 * c) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        have h2 : 3 * (2 * n + 1 + 2 ^ m) + 1 ≤ 16 * 2 ^ ((c + 1) * L + 2 * c) := by
          have hn2 : n ≤ 2 ^ L := le_trans hnL (OMA.PneNPR16H2.nat_le_two_pow L)
          have hpow2 : 2 ^ L ≤ 2 ^ ((c + 1) * L + 2 * c) := Nat.pow_le_pow_right (by decide) (by nlinarith)
          have hpos : 1 ≤ 2 ^ ((c + 1) * L + 2 * c) := Nat.one_le_pow _ 2 (by decide)
          omega
        calc 3 * (2 * n + 1 + 2 ^ m) + 1
            ≤ 16 * 2 ^ ((c + 1) * L + 2 * c) := h2
          _ = 2 ^ ((c + 1) * L + 2 * c + 4) := by rw [pow_add]; ring
      have hsM_le : sM ≤ 2 ^ (d * ((c + 1) * L + 2 * c + 4) + K) := by
        have h1 := le_trans hsM (OMA.PneNPR16H2.poly_le_pow M.time (bitEncode y).length)
        have h2 : ((bitEncode y).length + 1) ^ d ≤ 2 ^ (d * ((c + 1) * L + 2 * c + 4)) := by
          rw [mul_comm, pow_mul]
          exact Nat.pow_le_pow_left hy_len d
        have h3 : K ≤ 2 ^ K := OMA.PneNPR16H2.nat_le_two_pow K
        calc sM ≤ K * ((bitEncode y).length + 1) ^ d := h1
          _ ≤ 2 ^ K * 2 ^ (d * ((c + 1) * L + 2 * c + 4)) := Nat.mul_le_mul h3 h2
          _ = 2 ^ (d * ((c + 1) * L + 2 * c + 4) + K) := by rw [← pow_add, Nat.add_comm]
      have hH_le : sH ≤ 2 ^ (2 * L + 2 + (p.natDegree + 1) * (18 * c + 3)) := by
        have hquad : p.eval (n + 1) * (2 * n + 4) + 3 ≤ (18 * c + 3) * (L + 1) ^ 2 := by
          have h1 : p.eval (n + 1) * (2 * n + 4) ≤ (c * L + 2 * c) * (2 * L + 4) :=
            Nat.mul_le_mul hp1_le (by omega)
          nlinarith
        have hstep1 : sH ≤ ((p.natDegree + 1) * (18 * c + 3)) * (L + 1) ^ 2 := by
          calc sH ≤ (p.natDegree + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) := hsH
            _ ≤ (p.natDegree + 1) * ((18 * c + 3) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ hquad
            _ = ((p.natDegree + 1) * (18 * c + 3)) * (L + 1) ^ 2 := by ring
        have hL2 : (L + 1) ^ 2 ≤ 2 ^ (2 * L + 2) := by
          have hL1 : L + 1 ≤ 2 ^ (L + 1) := OMA.PneNPR16H2.nat_le_two_pow (L + 1)
          have hsq := Nat.pow_le_pow_left hL1 2
          rw [← pow_mul] at hsq
          have heq : (L + 1) * 2 = 2 * L + 2 := by ring
          rwa [heq] at hsq
        have hcoef : (p.natDegree + 1) * (18 * c + 3) ≤ 2 ^ ((p.natDegree + 1) * (18 * c + 3)) :=
          OMA.PneNPR16H2.nat_le_two_pow _
        calc sH ≤ ((p.natDegree + 1) * (18 * c + 3)) * (L + 1) ^ 2 := hstep1
          _ ≤ 2 ^ ((p.natDegree + 1) * (18 * c + 3)) * 2 ^ (2 * L + 2) := Nat.mul_le_mul hcoef hL2
          _ = 2 ^ (2 * L + 2 + (p.natDegree + 1) * (18 * c + 3)) := by rw [← pow_add, Nat.add_comm]
      set E := d * ((c + 1) * L + 2 * c + 4) + K + (p.natDegree + 1) * (18 * c + 3) + (c + 2) * L + 2 * c + 10
      have hCE : E + 5 ≤ C * L + C := by
        have hA : A ≤ C := le_max_left _ _
        have hB : B ≤ C := le_max_right _ _
        have hE_eq : E + 5 = A * L + B := by
          dsimp only [E, A, B]; ring
        rw [hE_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_right L hA) hB
      have hsum_le : sM + ((delimit x).length + 1) + (2 ^ m + 1) + sE + 1 + (n + 1) + sH + (n + 1) ≤
          32 * 2 ^ E := by
        rw [OMA.PneNPR16H2.len_delimit]
        have hmul1 : c * L ≤ (c + 2) * L := Nat.mul_le_mul_right L (by omega)
        have hmul2 : 2 * L ≤ (c + 2) * L := Nat.mul_le_mul_right L (by omega)
        have hmul3 : L ≤ (c + 2) * L := Nat.le_mul_of_pos_left L (by omega)
        have h1 : sM ≤ 2 ^ E := le_trans hsM_le (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
        have h2 : 2 ^ m ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
        have h3 : n ≤ 2 ^ E := le_trans (le_trans hnL (OMA.PneNPR16H2.nat_le_two_pow L))
          (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
        have h4 : m ≤ 2 ^ E := le_trans (le_trans hm_le (OMA.PneNPR16H2.nat_le_two_pow (c * L + c)))
          (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
        have h5 : sH ≤ 2 ^ E := le_trans hH_le (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
        have h6 : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by decide)
        omega
      calc sM + ((delimit x).length + 1) + (2 ^ m + 1) + sE + 1 + (n + 1) + sH + (n + 1)
          ≤ 32 * 2 ^ E := hsum_le
        _ = 2 ^ (E + 5) := by rw [pow_add]; ring
        _ ≤ 2 ^ (C * L + C) := Nat.pow_le_pow_right (by decide) hCE
    · rw [hinit, Function.iterate_add_apply, hpx, Function.iterate_add_apply, hrunH,
        Function.iterate_add_apply, hdn, Function.iterate_add_apply, Function.iterate_one, hei,
        Function.iterate_add_apply, hrunE, Function.iterate_add_apply, hep,
        Function.iterate_add_apply, hed]
      erw [hinitM, hrunMN]
      exact congrArg some hhaltM
  refine ⟨⟨Classical.choose h_ex, ?_⟩, (Classical.choose_spec h_ex).1⟩
  have hspec := (Classical.choose_spec h_ex).2
  have hin : List.map (Equiv.refl Bool).invFun (bitEncode x) = bitEncode x := List.map_id _
  have hout : List.map M.outputAlphabet.invFun (bitEncode (D y)) = [M.outputAlphabet.symm (D y)] := rfl
  exact (congrArg (fun l : List Bool =>
    (flip bind M'.step)^[Classical.choose h_ex] (some (initList M' l))) hin).trans
    (hspec.trans (congrArg (fun l => some (haltList M' l)) hout.symm))
