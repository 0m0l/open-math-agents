import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1

-- Step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H2: Bit-query NP relation and polytime inverter
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR2H3R4H1R1H2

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
    (∃ y pos, u = delimit y ++ pos ∧ undelimit u = some (y, pos)) ∨
    (undelimit u = none ∧ ∃ y, u = dPref y ∨ u = dPref y ++ [true]) := by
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
          rcases ih r₂.length hlt r₂ rfl with ⟨y, pos, rfl, hu⟩ | ⟨hu, y, rfl | rfl⟩
          · refine Or.inl ⟨b₂ :: y, pos, rfl, ?_⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: y, Or.inl rfl⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: y, Or.inr rfl⟩
            simp [undelimit, hu]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def relFun (f : List Bool → List Bool) (xw : List Bool × List Bool) : Bool :=
  match undelimit xw.1 with
  | none => false
  | some (y, pos) => decide (f xw.2 = y) && xw.2[pos.length]?.getD false

private def invFun (test : ((List Bool × List Bool) × List Bool) → Bool)
    (arg : (List Bool × List Bool) × List Bool) : List Bool :=
  (List.range arg.2.length).map fun i =>
    test (arg.1, delimit arg.2 ++ List.replicate i false)

namespace VerR

private inductive Aux
  | inp | yBuf | pos | wBuf | tmp | acc | out
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .yBuf, .pos, .wBuf, .tmp, .acc, .out},
    by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph
  | py | revY | ppos | pw | revW | skipPos | drainW | mvF | cmpY
  | dMOut | dInp | dY | dPos | dW | dT | dAcc
  deriving DecidableEq

private def phEquiv : Ph ≃ Fin 16 where
  toFun
    | .py => 0 | .revY => 1 | .ppos => 2 | .pw => 3 | .revW => 4
    | .skipPos => 5 | .drainW => 6 | .mvF => 7 | .cmpY => 8 | .dMOut => 9
    | .dInp => 10 | .dY => 11 | .dPos => 12 | .dW => 13 | .dT => 14 | .dAcc => 15
  invFun
    | ⟨0, _⟩ => .py | ⟨1, _⟩ => .revY | ⟨2, _⟩ => .ppos | ⟨3, _⟩ => .pw | ⟨4, _⟩ => .revW
    | ⟨5, _⟩ => .skipPos | ⟨6, _⟩ => .drainW | ⟨7, _⟩ => .mvF | ⟨8, _⟩ => .cmpY | ⟨9, _⟩ => .dMOut
    | ⟨10, _⟩ => .dInp | ⟨11, _⟩ => .dY | ⟨12, _⟩ => .dPos | ⟨13, _⟩ => .dW | ⟨14, _⟩ => .dT
    | ⟨15, _⟩ => .dAcc | ⟨_ + 16, h⟩ => absurd h (by omega)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private instance : Fintype Ph := Fintype.ofEquiv _ phEquiv.symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M s₁) (lS M s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .cmpY

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .py =>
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
               .push (.inl .tmp) (fun v => v.2.1.getD false) <|
               .load (fun v => (v.1, none, none)) <|
               .goto fun _ => .inr .py)
              (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp))
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .revY))
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp)
  | .inr .revY =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .yBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revY)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .ppos)
  | .inr .ppos =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .pos) (fun _ => true) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .ppos)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .pw)
  | .inr .pw =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o, none)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun v => v.2.1.getD false) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .tmp) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .pw)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .revW)
  | .inr .revW =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inl .wBuf) (fun v => v.2.1.getD false) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .revW)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .skipPos)
  | .inr .skipPos =>
    .pop (.inl .pos) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.pop (.inl .wBuf) (fun v _ => v) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .skipPos)
        (.pop (.inl .wBuf) (fun v o => (v.1, o, none)) <|
         .branch (fun v => v.2.1 == some true)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainW)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp))
  | .inr .drainW =>
    .pop (.inl .wBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .drainW)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .mvF)
  | .inr .mvF =>
    .pop (.inl .acc) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.1.getD false)) <|
         .load (fun v => (v.1, none, none)) <|
         .goto fun _ => .inr .mvF)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inl M.main)
  | .inr .cmpY =>
    .pop (.inr M.k₁) (fun v o => (M.initialState, o.map eOut, none)) <|
      .branch (fun v => v.2.1 == some true)
        (.pop (.inr M.k₁) (fun v o => (v.1, o.map eOut, none)) <|
         .pop (.inr M.k₁) (fun v _ => v) <|
         .pop (.inl .yBuf) (fun v o => (v.1, v.2.1, o)) <|
         .branch (fun v => v.2.2.isSome && (v.2.1 == v.2.2))
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .cmpY)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dMOut))
        (.pop (.inl .yBuf) (fun v o => (v.1, o, none)) <|
         .branch (fun v => v.2.1.isSome)
           (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp)
           (.push (.inl .out) (fun _ => true) <|
            .load (fun v => (v.1, none, none)) <|
            .halt))
  | .inr .dMOut =>
    .pop (.inr M.k₁) (fun v o => (v.1, o.map eOut, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dMOut)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp)
  | .inr .dInp =>
    .pop (.inl .inp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dInp)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dY)
  | .inr .dY =>
    .pop (.inl .yBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dY)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dPos)
  | .inr .dPos =>
    .pop (.inl .pos) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dPos)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dW)
  | .inr .dW =>
    .pop (.inl .wBuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dW)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dT)
  | .inr .dT =>
    .pop (.inl .tmp) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dT)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dAcc)
  | .inr .dAcc =>
    .pop (.inl .acc) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (fun v => (v.1, none, none)) <| .goto fun _ => .inr .dAcc)
        (.push (.inl .out) (fun _ => false) <|
         .load (fun v => (v.1, none, none)) <|
         .halt)

private def N (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .py
    σ := M.σ × Option Bool × Option Bool
    initialState := (M.initialState, none, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut }

private def mk (M : FinTM2) (i y p w t a o : List Bool)
    (S : ∀ k : M.K, List (M.Γ k)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .yBuf => y
  | .inl .pos => p
  | .inl .wBuf => w
  | .inl .tmp => t
  | .inl .acc => a
  | .inl .out => o
  | .inr k => S k

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y : List Bool) (cfg : M.Cfg) : (N M eIn eOut).Cfg where
  l := match cfg.l with | none => some (.inr .cmpY) | some l => some (.inl l)
  var := (cfg.var, none, none)
  stk := mk M [] y [] [] [] [] [] cfg.stk

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y : List Bool) (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (lS M s) (v, none, none) (mk M [] y [] [] [] [] [] S) =
      lC M eIn eOut y (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] y [] [] [] [] [] S) (.inr k) (f v :: S k) =
        mk M [] y [] [] [] [] [] (update S k (f v :: S k)) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _) | x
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
    have hstk : update (mk M [] y [] [] [] [] [] S) (.inr k) (S k).tail =
        mk M [] y [] [] [] [] [] (update S k (S k).tail) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _) | x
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

private lemma iter_lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (y : List Bool) :
    ∀ (t : ℕ) (cfg cfg' : M.Cfg),
      (flip bind M.step)^[t] (some cfg) = some cfg' →
      (flip bind (N M eIn eOut).step)^[t] (some (lC M eIn eOut y cfg)) =
        some (lC M eIn eOut y cfg') := by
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
      have hstepN : flip bind (N M eIn eOut).step (some (lC M eIn eOut y ⟨some l, var, stk⟩)) =
          some (lC M eIn eOut y (TM2.stepAux (M.m l) var stk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M eIn eOut y (M.m l) var stk)
      rw [hstep] at h; rw [hstepN]; exact ih _ _ h

private lemma run_py_dPref (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y rest t : List Bool) :
    (flip bind (N M eIn eOut).step)^[y.length]
      (some { l := some (.inr .py), var := (M.initialState, none, none),
              stk := mk M (dPref (bitEncode (dPref y)) ++ rest) [] [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr .py), var := (M.initialState, none, none),
             stk := mk M rest [] [] [] (y.reverse ++ t) [] [] (fun _ => []) } := by
  induction y generalizing t with
  | nil => simp [dPref]; rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hpref : dPref (bitEncode (dPref (b :: bs))) ++ rest =
        true :: true :: true :: true :: true :: false ::
        true :: true :: true :: b :: true :: false ::
        (dPref (bitEncode (dPref bs)) ++ rest) := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .py), var := (M.initialState, none, none),
                stk := mk M (dPref (bitEncode (dPref (b :: bs))) ++ rest) [] [] [] t [] [] (fun _ => []) }) =
        some { l := some (.inr .py), var := (M.initialState, none, none),
               stk := mk M (dPref (bitEncode (dPref bs)) ++ rest) [] [] [] (b :: t) [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: t)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_py_ok (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y pos w : List Bool) :
    (flip bind (N M eIn eOut).step)^[y.length + 1]
      (some { l := some (.inr .py), var := (M.initialState, none, none),
              stk := mk M (bitEncode (delimit y ++ pos, w)) [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .revY), var := (M.initialState, none, none),
             stk := mk M (delimit (bitEncode pos) ++ bitEncode w) [] [] [] y.reverse [] [] (fun _ => []) } := by
  have henc : bitEncode (delimit y ++ pos, w) =
      dPref (bitEncode (dPref y)) ++
      (true :: true :: true :: false :: true :: false :: (delimit (bitEncode pos) ++ bitEncode w)) := by
    change delimit (bitEncode (delimit y ++ pos)) ++ bitEncode w = _
    have hdy : delimit y = dPref y ++ [false] := by
      rw [← List.append_nil y, delimit_append]; simp [delimit]
    rw [bitEncode_append, delimit_append, hdy, bitEncode_append, dPref_append,
      List.append_assoc, List.append_assoc]; rfl
  rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
  have h0 := run_py_dPref M eIn eOut y
    (true :: true :: true :: false :: true :: false :: (delimit (bitEncode pos) ++ bitEncode w)) []
  simp only [List.append_nil] at h0; rw [h0]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
    mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma run_py_none (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (u w y : List Bool) (hu : u = dPref y ∨ u = dPref y ++ [true]) :
    (flip bind (N M eIn eOut).step)^[y.length + 1]
      (some { l := some (.inr .py), var := (M.initialState, none, none),
              stk := mk M (bitEncode (u, w)) [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none, none),
             stk := mk M (bitEncode w) [] [] [] y.reverse [] [] (fun _ => []) } := by
  rcases hu with rfl | rfl
  · have henc : bitEncode (dPref y, w) = dPref (bitEncode (dPref y)) ++ (false :: bitEncode w) := by
      change delimit (bitEncode (dPref y)) ++ bitEncode w = _
      have hd : delimit (bitEncode (dPref y)) = dPref (bitEncode (dPref y)) ++ [false] := by
        rw [← List.append_nil (bitEncode (dPref y)), delimit_append]; simp [delimit]
      rw [hd, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_py_dPref M eIn eOut y (false :: bitEncode w) []
    simp only [List.append_nil] at h0; rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  · have henc : bitEncode (dPref y ++ [true], w) =
        dPref (bitEncode (dPref y)) ++
        (true :: true :: true :: true :: true :: false :: false :: bitEncode w) := by
      change delimit (bitEncode (dPref y ++ [true])) ++ bitEncode w = _
      rw [bitEncode_append, delimit_append, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_py_dPref M eIn eOut y
      (true :: true :: true :: true :: true :: false :: false :: bitEncode w) []
    simp only [List.append_nil] at h0; rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma run_revY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (i : List Bool) :
    ∀ (t y : List Bool), (flip bind (N M eIn eOut).step)^[t.length + 1]
      (some { l := some (.inr .revY), var := (M.initialState, none, none),
              stk := mk M i y [] [] t [] [] (fun _ => []) }) =
      some { l := some (.inr .ppos), var := (M.initialState, none, none),
             stk := mk M i (t.reverse ++ y) [] [] [] [] [] (fun _ => []) } := by
  intro t; induction t with
  | nil =>
    intro y; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro y; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .revY), var := (M.initialState, none, none),
                stk := mk M i y [] [] (b :: bs) [] [] (fun _ => []) }) =
        some { l := some (.inr .revY), var := (M.initialState, none, none),
               stk := mk M i (b :: y) [] [] bs [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: y)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_ppos (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pos rest y : List Bool) (p : ℕ) :
    (flip bind (N M eIn eOut).step)^[pos.length + 1]
      (some { l := some (.inr .ppos), var := (M.initialState, none, none),
              stk := mk M (delimit (bitEncode pos) ++ rest) y (List.replicate p true) [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .pw), var := (M.initialState, none, none),
             stk := mk M rest y (List.replicate (p + pos.length) true) [] [] [] [] (fun _ => []) } := by
  induction pos generalizing p with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Nat.add_zero, Function.iterate_one]
    have hnil : delimit (bitEncode ([] : List Bool)) ++ rest = false :: rest := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (b :: bs)) ++ rest =
        true :: true :: true :: b :: true :: false :: (delimit (bitEncode bs) ++ rest) := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .ppos), var := (M.initialState, none, none),
                stk := mk M (delimit (bitEncode (b :: bs)) ++ rest) y (List.replicate p true) [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .ppos), var := (M.initialState, none, none),
               stk := mk M (delimit (bitEncode bs) ++ rest) y (List.replicate (p + 1) true) [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (p + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_pw (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (w y p t a : List Bool) :
    (flip bind (N M eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .pw), var := (M.initialState, none, none),
              stk := mk M (bitEncode w) y p [] t a [] (fun _ => []) }) =
      some { l := some (.inr .revW), var := (M.initialState, none, none),
             stk := mk M [] y p [] (w.reverse ++ t) ((bitEncode w).reverse ++ a) [] (fun _ => []) } := by
  induction w generalizing t a with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : bitEncode (b :: bs) = true :: b :: false :: bitEncode bs := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .pw), var := (M.initialState, none, none),
                stk := mk M (bitEncode (b :: bs)) y p [] t a [] (fun _ => []) }) =
        some { l := some (.inr .pw), var := (M.initialState, none, none),
               stk := mk M (bitEncode bs) y p [] (b :: t) (false :: b :: true :: a) [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: t) (false :: b :: true :: a)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · simp [List.reverse_cons, List.append_assoc]
    · have hrev : (bitEncode (b :: bs)).reverse = (bitEncode bs).reverse ++ [false, b, true] := by
        change (true :: b :: false :: bitEncode bs).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl

private lemma run_revW (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y p a : List Bool) :
    ∀ (t w : List Bool), (flip bind (N M eIn eOut).step)^[t.length + 1]
      (some { l := some (.inr .revW), var := (M.initialState, none, none),
              stk := mk M [] y p w t a [] (fun _ => []) }) =
      some { l := some (.inr .skipPos), var := (M.initialState, none, none),
             stk := mk M [] y p (t.reverse ++ w) [] a [] (fun _ => []) } := by
  intro t; induction t with
  | nil =>
    intro w; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro w; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .revW), var := (M.initialState, none, none),
                stk := mk M [] y p w (b :: bs) a [] (fun _ => []) }) =
        some { l := some (.inr .revW), var := (M.initialState, none, none),
               stk := mk M [] y p (b :: w) bs a [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: w)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_skipPos (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y a : List Bool) :
    ∀ (p : ℕ) (w : List Bool), (flip bind (N M eIn eOut).step)^[p + 1]
      (some { l := some (.inr .skipPos), var := (M.initialState, none, none),
              stk := mk M [] y (List.replicate p true) w [] a [] (fun _ => []) }) =
      some { l := some (.inr (if w[p]?.getD false then .drainW else .dInp)),
             var := (M.initialState, none, none),
             stk := mk M [] y [] (w.drop (p + 1)) [] a [] (fun _ => []) } := by
  intro p; induction p with
  | zero =>
    intro w; rw [Nat.zero_add, Function.iterate_one]
    cases w with
    | nil =>
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false,
        List.getElem?_nil, Option.getD, Bool.false_eq_true, ↓reduceIte, List.drop_nil]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs =>
      cases b <;> (
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false, cond_true,
          List.getElem?_cons_zero, Option.getD, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, List.drop_succ_cons, List.drop_zero]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update])
  | succ p ih =>
    intro w; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .skipPos), var := (M.initialState, none, none),
                stk := mk M [] y (List.replicate (p + 1) true) w [] a [] (fun _ => []) }) =
        some { l := some (.inr .skipPos), var := (M.initialState, none, none),
               stk := mk M [] y (List.replicate p true) w.tail [] a [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih w.tail]
    have hget : w.tail[p]? = w[p + 1]? := by cases w <;> simp
    have hdrop : w.tail.drop (p + 1) = w.drop (p + 1 + 1) := by cases w <;> simp
    rw [hget, hdrop]

private lemma run_drainW (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y a : List Bool) (w : List Bool) :
    (flip bind (N M eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .drainW), var := (M.initialState, none, none),
              stk := mk M [] y [] w [] a [] (fun _ => []) }) =
      some { l := some (.inr .mvF), var := (M.initialState, none, none),
             stk := mk M [] y [] [] [] a [] (fun _ => []) } := by
  induction w with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .drainW), var := (M.initialState, none, none),
                stk := mk M [] y [] (b :: bs) [] a [] (fun _ => []) }) =
        some { l := some (.inr .drainW), var := (M.initialState, none, none),
               stk := mk M [] y [] bs [] a [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_mvF (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) (y : List Bool) :
    ∀ (a : List Bool) (bs : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[a.length + 1]
        (some { l := some (.inr .mvF), var := (M.initialState, none, none),
                stk := mk M [] y [] [] [] a [] (update (fun _ => []) M.k₀ bs) }) =
        some (lC M eIn eOut y (initList M (a.reverse.map eIn.symm ++ bs))) := by
  intro a; induction a with
  | nil =>
    intro bs; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false, lC, initList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .mvF), var := (M.initialState, none, none),
                stk := mk M [] y [] [] [] (b :: as) [] (update (fun _ => []) M.k₀ bs) }) =
        some { l := some (.inr .mvF), var := (M.initialState, none, none),
               stk := mk M [] y [] [] [] as [] (update (fun _ => []) M.k₀ (eIn.symm b :: bs)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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

private lemma run_dMOut (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y : List Bool) (bs : List (M.Γ M.k₁)) :
    (flip bind (N M eIn eOut).step)^[bs.length + 1]
      (some { l := some (.inr .dMOut), var := (M.initialState, none, none),
              stk := mk M [] y [] [] [] [] [] (update (fun _ => []) M.k₁ bs) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none, none),
             stk := mk M [] y [] [] [] [] [] (fun _ => []) } := by
  induction bs with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
    simp only [update_self, List.head?, List.tail, Option.map, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .dMOut), var := (M.initialState, none, none),
                stk := mk M [] y [] [] [] [] [] (update (fun _ => []) M.k₁ (b :: bs)) }) =
        some { l := some (.inr .dMOut), var := (M.initialState, none, none),
               stk := mk M [] y [] [] [] [] [] (update (fun _ => []) M.k₁ bs) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, List.head?, List.tail, Option.map, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
    rw [h1]; exact ih

private lemma run_drain (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i y p w t a : List Bool) :
    ∃ steps ≤ i.length + y.length + p.length + w.length + t.length + a.length + 6,
      (flip bind (N M eIn eOut).step)^[steps]
        (some { l := some (.inr .dInp), var := (M.initialState, none, none),
                stk := mk M i y p w t a [] (fun _ => []) }) =
        some (haltList (N M eIn eOut) [false]) := by
  have h1 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dInp), var := (M.initialState, none, none), stk := mk M l y p w t a [] (fun _ => []) }) =
      some { l := some (.inr .dY), var := (M.initialState, none, none), stk := mk M [] y p w t a [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dInp), var := (M.initialState, none, none), stk := mk M (b :: bs) y p w t a [] (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none, none), stk := mk M bs y p w t a [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dY), var := (M.initialState, none, none), stk := mk M [] l p w t a [] (fun _ => []) }) =
      some { l := some (.inr .dPos), var := (M.initialState, none, none), stk := mk M [] [] p w t a [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dY), var := (M.initialState, none, none), stk := mk M [] (b :: bs) p w t a [] (fun _ => []) }) =
          some { l := some (.inr .dY), var := (M.initialState, none, none), stk := mk M [] bs p w t a [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dPos), var := (M.initialState, none, none), stk := mk M [] [] l w t a [] (fun _ => []) }) =
      some { l := some (.inr .dW), var := (M.initialState, none, none), stk := mk M [] [] [] w t a [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dPos), var := (M.initialState, none, none), stk := mk M [] [] (b :: bs) w t a [] (fun _ => []) }) =
          some { l := some (.inr .dPos), var := (M.initialState, none, none), stk := mk M [] [] bs w t a [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dW), var := (M.initialState, none, none), stk := mk M [] [] [] l t a [] (fun _ => []) }) =
      some { l := some (.inr .dT), var := (M.initialState, none, none), stk := mk M [] [] [] [] t a [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dW), var := (M.initialState, none, none), stk := mk M [] [] [] (b :: bs) t a [] (fun _ => []) }) =
          some { l := some (.inr .dW), var := (M.initialState, none, none), stk := mk M [] [] [] bs t a [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h5 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dT), var := (M.initialState, none, none), stk := mk M [] [] [] [] l a [] (fun _ => []) }) =
      some { l := some (.inr .dAcc), var := (M.initialState, none, none), stk := mk M [] [] [] [] [] a [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dT), var := (M.initialState, none, none), stk := mk M [] [] [] [] (b :: bs) a [] (fun _ => []) }) =
          some { l := some (.inr .dT), var := (M.initialState, none, none), stk := mk M [] [] [] [] bs a [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h6 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dAcc), var := (M.initialState, none, none), stk := mk M [] [] [] [] [] l [] (fun _ => []) }) =
      some (haltList (N M eIn eOut) [false]) := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false, haltList]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dAcc), var := (M.initialState, none, none), stk := mk M [] [] [] [] [] (b :: bs) [] (fun _ => []) }) =
          some { l := some (.inr .dAcc), var := (M.initialState, none, none), stk := mk M [] [] [] [] [] bs [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  refine ⟨(a.length + 1) + (t.length + 1) + (w.length + 1) + (p.length + 1) + (y.length + 1) + (i.length + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, h1 i, Function.iterate_add_apply, h2 y,
      Function.iterate_add_apply, h3 p, Function.iterate_add_apply, h4 w,
      Function.iterate_add_apply, h5 t, h6 a]

private lemma run_cmpY (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (z y : List Bool) (v : M.σ),
      ∃ steps ≤ 4 * z.length + y.length + 10,
        (flip bind (N M eIn eOut).step)^[steps]
          (some { l := some (.inr .cmpY), var := (v, none, none),
                  stk := mk M [] y [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode z).map eOut.symm)) }) =
          some (haltList (N M eIn eOut) [decide (z = y)]) := by
  intro z; induction z with
  | nil =>
    intro y v
    cases y with
    | nil =>
      refine ⟨1, by simp, ?_⟩
      have hnil : bitEncode ([] : List Bool) = [] := rfl
      rw [hnil, List.map_nil, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, haltList]
      simp only [update_self, List.head?, List.tail, Option.map, Option.isSome, cond_false, decide_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
    | cons y0 ys =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .cmpY), var := (v, none, none),
                  stk := mk M [] (y0 :: ys) [] [] [] [] [] (update (fun _ => []) M.k₁ []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none, none),
                 stk := mk M [] ys [] [] [] [] [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, List.head?, List.tail, Option.map, Option.isSome, cond_true, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M eIn eOut [] ys [] [] [] []
      refine ⟨sD + 1, by simp at hsD ⊢; omega, ?_⟩
      have hnil : bitEncode ([] : List Bool) = [] := rfl
      rw [hnil, List.map_nil, Function.iterate_add_apply, Function.iterate_one, h1]
      simpa using hrunD
  | cons z0 zs ih =>
    intro y v
    have hmap : (bitEncode (z0 :: zs)).map eOut.symm =
        eOut.symm true :: eOut.symm z0 :: eOut.symm false :: (bitEncode zs).map eOut.symm := rfl
    cases y with
    | nil =>
      have h1 : flip bind (N M eIn eOut).step
          (some { l := some (.inr .cmpY), var := (v, none, none),
                  stk := mk M [] [] [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode (z0 :: zs)).map eOut.symm)) }) =
          some { l := some (.inr .dMOut), var := (M.initialState, none, none),
                 stk := mk M [] [] [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode zs).map eOut.symm)) } := by
        rw [hmap]
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
        simp only [update_self, List.head?, List.tail, Option.map, Equiv.apply_symm_apply,
          beq_self_eq_true, Option.isSome, Bool.false_and, cond_true, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
      have hdm := run_dMOut M eIn eOut [] ((bitEncode zs).map eOut.symm)
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M eIn eOut [] [] [] [] [] []
      refine ⟨sD + (((bitEncode zs).map eOut.symm).length + 1) + 1, ?_, ?_⟩
      · simp only [List.length_nil, List.length_map, len_bitEncode_list, List.length_cons] at hsD ⊢; omega
      · rw [Function.iterate_add_apply, Function.iterate_one, h1, Function.iterate_add_apply, hdm]
        simpa using hrunD
    | cons y0 ys =>
      by_cases heq : z0 = y0
      · subst heq
        have h1 : flip bind (N M eIn eOut).step
            (some { l := some (.inr .cmpY), var := (v, none, none),
                    stk := mk M [] (z0 :: ys) [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode (z0 :: zs)).map eOut.symm)) }) =
            some { l := some (.inr .cmpY), var := (M.initialState, none, none),
                   stk := mk M [] ys [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode zs).map eOut.symm)) } := by
          rw [hmap]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux]
          simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            not_false_eq_true, mk, List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
            beq_self_eq_true, Option.isSome_some, Bool.true_and, cond_true]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
        obtain ⟨sRest, hsRest, hrunRest⟩ := ih ys M.initialState
        refine ⟨sRest + 1, by simp; omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, h1]
        simpa using hrunRest
      · have hne : (some z0 == some y0) = false := by
          cases z0 <;> cases y0 <;> simp at heq ⊢
        have h1 : flip bind (N M eIn eOut).step
            (some { l := some (.inr .cmpY), var := (v, none, none),
                    stk := mk M [] (y0 :: ys) [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode (z0 :: zs)).map eOut.symm)) }) =
            some { l := some (.inr .dMOut), var := (M.initialState, none, none),
                   stk := mk M [] ys [] [] [] [] [] (update (fun _ => []) M.k₁ ((bitEncode zs).map eOut.symm)) } := by
          rw [hmap]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux]
          simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            not_false_eq_true, mk, List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
            beq_self_eq_true, Option.isSome_some, Bool.true_and, cond_true]
          rw [hne]
          dsimp only [cond_false]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
        have hdm := run_dMOut M eIn eOut ys ((bitEncode zs).map eOut.symm)
        obtain ⟨sD, hsD, hrunD⟩ := run_drain M eIn eOut [] ys [] [] [] []
        refine ⟨sD + (((bitEncode zs).map eOut.symm).length + 1) + 1, ?_, ?_⟩
        · simp only [List.length_nil, List.length_map, len_bitEncode_list, List.length_cons] at hsD ⊢; omega
        · rw [Function.iterate_add_apply, Function.iterate_one, h1, Function.iterate_add_apply, hdm]
          have hne_l : z0 :: zs ≠ y0 :: ys := by intro h; exact heq (List.cons.inj h).1
          rw [decide_eq_false hne_l]
          exact hrunD

theorem isPolyTime_relFun (f : List Bool → List Bool) (hf : IsPolyTime f)
    (hlen : ∀ x, (f x).length = x.length) : IsPolyTime (relFun f) := by
  obtain ⟨M⟩ := hf
  let M' := N M.tm M.inputAlphabet M.outputAlphabet
  let Ptot : Polynomial ℕ := M.time + 20 * Polynomial.X + 30
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Ptot
    outputsFun := fun xw => ?_
  }⟩
  rcases xw with ⟨u, w⟩
  suffices hEx : ∃ s ≤ Ptot.eval (bitEncode (u, w)).length,
      (flip bind M'.step)^[s] (some (initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (u, w))))) =
        some (haltList M' (List.map (Equiv.refl Bool).invFun [relFun f (u, w)])) by
    exact Classical.choice (let ⟨s, hle, hs⟩ := hEx; ⟨⟨⟨s, hs⟩, hle⟩⟩)
  set L := (bitEncode (u, w)).length
  have hL_eq : L = 6 * u.length + 3 * w.length + 1 := by
    change (delimit (bitEncode u) ++ bitEncode w).length = _
    rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]; omega
  have hPtot : Ptot.eval L = M.time.eval L + 20 * L + 30 := by simp [Ptot]
  have hinit : initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (u, w))) =
      { l := some (.inr .py), var := (M.tm.initialState, none, none),
        stk := mk M.tm (bitEncode (u, w)) [] [] [] [] [] [] (fun _ => []) } := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Equiv.invFun_as_coe, List.map_id, initList, M', N]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  rw [hinit]
  rcases undelimit_cases u with ⟨y, pos, rfl, h_und⟩ | ⟨h_und, y, hu_eq⟩
  · have hy_le : y.length ≤ L := by
      have : (delimit y ++ pos).length = 2 * y.length + 1 + pos.length := by
        rw [List.length_append, len_delimit]
      omega
    have hpos_le : pos.length ≤ L := by
      have : (delimit y ++ pos).length = 2 * y.length + 1 + pos.length := by
        rw [List.length_append, len_delimit]
      omega
    have hw_le : w.length ≤ L := by omega
    have hpy := run_py_ok M.tm M.inputAlphabet M.outputAlphabet y pos w
    have hry := run_revY M.tm M.inputAlphabet M.outputAlphabet (delimit (bitEncode pos) ++ bitEncode w) y.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hry
    have hpp := run_ppos M.tm M.inputAlphabet M.outputAlphabet pos (bitEncode w) y 0
    simp only [List.replicate_zero, Nat.zero_add] at hpp
    have hpw := run_pw M.tm M.inputAlphabet M.outputAlphabet w y (List.replicate pos.length true) [] []
    simp only [List.append_nil] at hpw
    have hrw := run_revW M.tm M.inputAlphabet M.outputAlphabet y (List.replicate pos.length true)
      (bitEncode w).reverse w.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrw
    have hsk := run_skipPos M.tm M.inputAlphabet M.outputAlphabet y (bitEncode w).reverse pos.length w
    cases hbit : w[pos.length]?.getD false with
    | false =>
      rw [hbit] at hsk; simp only [Bool.false_eq_true, ↓reduceIte] at hsk
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm M.inputAlphabet M.outputAlphabet [] y []
        (w.drop (pos.length + 1)) [] (bitEncode w).reverse
      have hdrop_le : (w.drop (pos.length + 1)).length ≤ w.length := by simp
      refine ⟨sD + (pos.length + 1) + (w.length + 1) + (w.length + 1) +
          (pos.length + 1) + (y.length + 1) + (y.length + 1), ?_, ?_⟩
      · rw [hPtot]; simp only [List.length_nil, List.length_reverse, len_bitEncode_list] at hsD; omega
      · rw [Function.iterate_add_apply, hpy, Function.iterate_add_apply, hry,
            Function.iterate_add_apply, hpp, Function.iterate_add_apply, hpw,
            Function.iterate_add_apply, hrw, Function.iterate_add_apply, hsk, hrunD]
        simp [relFun, h_und, hbit]; rfl
    | true =>
      rw [hbit] at hsk; simp only [↓reduceIte] at hsk
      have hdw := run_drainW M.tm M.inputAlphabet M.outputAlphabet y (bitEncode w).reverse
        (w.drop (pos.length + 1))
      have hmv := run_mvF M.tm M.inputAlphabet M.outputAlphabet y (bitEncode w).reverse []
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
      have hupd0 : update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] = fun _ => [] := by
        funext k; by_cases hk : k = M.tm.k₀
        · subst hk; simp [update]
        · simp [update, hk]
      rw [hupd0] at hmv
      obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun w
      change sM ≤ M.time.eval (bitEncode w).length at hsM
      have hrunMN := iter_lC M.tm M.inputAlphabet M.outputAlphabet y sM _ _ hrunM
      have hlC_halt : lC M.tm M.inputAlphabet M.outputAlphabet y
          (haltList M.tm (List.map M.outputAlphabet.invFun (instList.encode (f w)))) =
          { l := some (.inr .cmpY), var := (M.tm.initialState, none, none),
            stk := mk M.tm [] y [] [] [] [] []
              (update (fun _ => []) M.tm.k₁ ((bitEncode (f w)).map M.outputAlphabet.symm)) } := by
        dsimp only [lC, haltList]
        apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | s
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · by_cases hs : s = M.tm.k₁
          · subst hs; simp [mk, update]; rfl
          · simp [mk, update, hs]
      obtain ⟨sC, hsC, hrunC⟩ := run_cmpY M.tm M.inputAlphabet M.outputAlphabet (f w) y M.tm.initialState
      have hfw_len : (f w).length = w.length := hlen w
      have hw_enc_le : (bitEncode w).length ≤ L := by rw [len_bitEncode_list]; omega
      have hT_le : M.time.eval (bitEncode w).length ≤ M.time.eval L := eval_mono_nat M.time hw_enc_le
      have hdrop_le : (w.drop (pos.length + 1)).length ≤ w.length := by simp
      refine ⟨sC + sM + ((bitEncode w).length + 1) + ((w.drop (pos.length + 1)).length + 1) +
          (pos.length + 1) + (w.length + 1) + (w.length + 1) + (pos.length + 1) +
          (y.length + 1) + (y.length + 1), ?_, ?_⟩
      · rw [hPtot, len_bitEncode_list]; rw [hfw_len] at hsC; omega
      · rw [Function.iterate_add_apply, hpy, Function.iterate_add_apply, hry,
            Function.iterate_add_apply, hpp, Function.iterate_add_apply, hpw,
            Function.iterate_add_apply, hrw, Function.iterate_add_apply, hsk,
            Function.iterate_add_apply, hdw, Function.iterate_add_apply, hmv,
            Function.iterate_add_apply]
        erw [hrunMN]
        rw [hlC_halt, hrunC]
        simp [relFun, h_und, hbit]; rfl
  · have hy_le : y.length ≤ L := by
      rcases hu_eq with rfl | rfl
      · rw [len_dPref] at hL_eq; omega
      · rw [List.length_append, len_dPref] at hL_eq; omega
    have hpy := run_py_none M.tm M.inputAlphabet M.outputAlphabet u w y hu_eq
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm M.inputAlphabet M.outputAlphabet (bitEncode w) [] [] [] y.reverse []
    refine ⟨sD + (y.length + 1), ?_, ?_⟩
    · rw [hPtot]; simp only [List.length_nil, List.length_reverse, len_bitEncode_list] at hsD; omega
    · rw [Function.iterate_add_apply, hpy, hrunD]
      simp [relFun, h_und]; rfl

end VerR

namespace InvM

private inductive Aux
  | inp | pCopy | pTmp | yCopy | yTmp | rem | iCnt | tmp | acc | resRev | out
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .pCopy, .pTmp, .yCopy, .yTmp, .rem, .iCnt, .tmp, .acc, .resRev, .out},
    by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph
  | pp | py | iLoop | cpP1 | cpP2 | cpY1 | cpY2 | cpI1 | cpI2 | mvT | afterT
  | dP | dY | dI | emitRes
  deriving DecidableEq

private def phEquiv : Ph ≃ Fin 15 where
  toFun
    | .pp => 0 | .py => 1 | .iLoop => 2 | .cpP1 => 3 | .cpP2 => 4
    | .cpY1 => 5 | .cpY2 => 6 | .cpI1 => 7 | .cpI2 => 8 | .mvT => 9
    | .afterT => 10 | .dP => 11 | .dY => 12 | .dI => 13 | .emitRes => 14
  invFun
    | ⟨0, _⟩ => .pp | ⟨1, _⟩ => .py | ⟨2, _⟩ => .iLoop | ⟨3, _⟩ => .cpP1 | ⟨4, _⟩ => .cpP2
    | ⟨5, _⟩ => .cpY1 | ⟨6, _⟩ => .cpY2 | ⟨7, _⟩ => .cpI1 | ⟨8, _⟩ => .cpI2 | ⟨9, _⟩ => .mvT
    | ⟨10, _⟩ => .afterT | ⟨11, _⟩ => .dP | ⟨12, _⟩ => .dY | ⟨13, _⟩ => .dI | ⟨14, _⟩ => .emitRes
    | ⟨_ + 15, h⟩ => absurd h (by omega)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private instance : Fintype Ph := Fintype.ofEquiv _ phEquiv.symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M s₁) (lS M s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .afterT

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .pp =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .push (.inl .pCopy) (fun _ => true) <|
         .push (.inl .pCopy) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .pp)
        (.push (.inl .pCopy) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .py)
  | .inr .py =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => false) <|
         .push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun v => v.2.getD false) <|
         .push (.inl .yCopy) (fun _ => false) <|
         .push (.inl .rem) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .py)
        (.push (.inl .yCopy) (fun _ => true) <|
         .push (.inl .yCopy) (fun _ => false) <|
         .push (.inl .yCopy) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .iLoop)
  | .inr .iLoop =>
    .pop (.inl .rem) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpP1)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dP)
  | .inr .cpP1 =>
    .pop (.inl .pCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .pTmp) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpP1)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpP2)
  | .inr .cpP2 =>
    .pop (.inl .pTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .pCopy) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpP2)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpY1)
  | .inr .cpY1 =>
    .pop (.inl .yCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .yTmp) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpY1)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpY2)
  | .inr .cpY2 =>
    .pop (.inl .yTmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .yCopy) (fun v => v.2.getD false) <|
         .push (.inl .acc) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpY2)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpI1)
  | .inr .cpI1 =>
    .pop (.inl .iCnt) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .tmp) (fun _ => true) <|
         .push (.inl .acc) (fun _ => true) <|
         .push (.inl .acc) (fun _ => false) <|
         .push (.inl .acc) (fun _ => false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpI1)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cpI2)
  | .inr .cpI2 =>
    .pop (.inl .tmp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .iCnt) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cpI2)
        (.push (.inl .iCnt) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mvT)
  | .inr .mvT =>
    .pop (.inl .acc) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mvT)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inl M.main)
  | .inr .afterT =>
    .pop (.inr M.k₁) (fun v o => (M.initialState, o.map eOut)) <|
      .push (.inl .resRev) (fun v => v.2.getD false) <|
      .load (fun v => (v.1, none)) <|
      .goto fun _ => .inr .iLoop
  | .inr .dP =>
    .pop (.inl .pCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dP)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dY)
  | .inr .dY =>
    .pop (.inl .yCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dY)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dI)
  | .inr .dI =>
    .pop (.inl .iCnt) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dI)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .emitRes)
  | .inr .emitRes =>
    .pop (.inl .resRev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .out) (fun _ => false) <|
         .push (.inl .out) (fun v => v.2.getD false) <|
         .push (.inl .out) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .emitRes)
        (.load (fun v => (v.1, none)) <| .halt)

private def N (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .pp
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut }

private def mk (M : FinTM2) (i pc pt yc yt r ic t a rr o : List Bool)
    (S : ∀ k : M.K, List (M.Γ k)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .pCopy => pc
  | .inl .pTmp => pt
  | .inl .yCopy => yc
  | .inl .yTmp => yt
  | .inl .rem => r
  | .inl .iCnt => ic
  | .inl .tmp => t
  | .inl .acc => a
  | .inl .resRev => rr
  | .inl .out => o
  | .inr k => S k

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r ic rr : List Bool) (cfg : M.Cfg) : (N M eIn eOut).Cfg where
  l := match cfg.l with | none => some (.inr .afterT) | some l => some (.inl l)
  var := (cfg.var, none)
  stk := mk M [] pc [] yc [] r ic [] [] rr [] cfg.stk

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r ic rr : List Bool) (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (lS M s) (v, none) (mk M [] pc [] yc [] r ic [] [] rr [] S) =
      lC M eIn eOut pc yc r ic rr (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] pc [] yc [] r ic [] [] rr [] S) (.inr k) (f v :: S k) =
        mk M [] pc [] yc [] r ic [] [] rr [] (update S k (f v :: S k)) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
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
      · by_cases hx : x = k
        · subst hx; simp [mk, update]
        · simp [mk, update, hx]
    rw [hstk]; exact ih v (update S k (f v :: S k))
  | peek k f s ih => dsimp only [lS, TM2.stepAux, mk]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] pc [] yc [] r ic [] [] rr [] S) (.inr k) (S k).tail =
        mk M [] pc [] yc [] r ic [] [] rr [] (update S k (S k).tail) := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x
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

private lemma iter_lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r ic rr : List Bool) :
    ∀ (t : ℕ) (cfg cfg' : M.Cfg),
      (flip bind M.step)^[t] (some cfg) = some cfg' →
      (flip bind (N M eIn eOut).step)^[t] (some (lC M eIn eOut pc yc r ic rr cfg)) =
        some (lC M eIn eOut pc yc r ic rr cfg') := by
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
      have hstepN : flip bind (N M eIn eOut).step (some (lC M eIn eOut pc yc r ic rr ⟨some l, var, stk⟩)) =
          some (lC M eIn eOut pc yc r ic rr (TM2.stepAux (M.m l) var stk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg]
        exact congrArg some (stepAux_lS M eIn eOut pc yc r ic rr (M.m l) var stk)
      rw [hstep] at h; rw [hstepN]; exact ih _ _ h

private lemma run_pp (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (l rest pc : List Bool) :
    (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .pp), var := (M.initialState, none),
              stk := mk M (delimit l ++ rest) pc [] [] [] [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .py), var := (M.initialState, none),
             stk := mk M rest ((delimit l).reverse ++ pc) [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
  induction l generalizing pc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, delimit, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (b :: bs) ++ rest = true :: b :: (delimit bs ++ rest) := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .pp), var := (M.initialState, none),
                stk := mk M (delimit (b :: bs) ++ rest) pc [] [] [] [] [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .pp), var := (M.initialState, none),
               stk := mk M (delimit bs ++ rest) (b :: true :: pc) [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: true :: pc)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    have hrev : (delimit (b :: bs)).reverse = (delimit bs).reverse ++ [b, true] := by
      change (true :: b :: delimit bs).reverse = _; simp [List.reverse_cons, List.append_assoc]
    rw [hrev, List.append_assoc]; rfl

private lemma run_py (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (y pc yc : List Bool) (r : ℕ) :
    (flip bind (N M eIn eOut).step)^[y.length + 1]
      (some { l := some (.inr .py), var := (M.initialState, none),
              stk := mk M (bitEncode y) pc [] yc [] (List.replicate r true) [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .iLoop), var := (M.initialState, none),
             stk := mk M [] pc [] ((bitEncode (delimit y)).reverse ++ yc) []
               (List.replicate (r + y.length) true) [] [] [] [] [] (fun _ => []) } := by
  induction y generalizing yc r with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Nat.add_zero, Function.iterate_one]
    have hnil : bitEncode ([] : List Bool) = [] := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, delimit, List.head?, List.tail, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> (simp [mk, update]; try rfl)
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : bitEncode (b :: bs) = true :: b :: false :: bitEncode bs := rfl
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .py), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: bs)) pc [] yc [] (List.replicate r true) [] [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .py), var := (M.initialState, none),
               stk := mk M (bitEncode bs) pc [] (false :: b :: true :: false :: true :: true :: yc) []
                 (List.replicate (r + 1) true) [] [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (false :: b :: true :: false :: true :: true :: yc) (r + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (bitEncode (delimit (b :: bs))).reverse =
          (bitEncode (delimit bs)).reverse ++ [false, b, true, false, true, true] := by
        change (true :: true :: false :: true :: b :: false :: bitEncode (delimit bs)).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl
    · simp [Nat.add_comm, Nat.add_left_comm]

private lemma run_cpP1 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc r ic rr : List Bool) :
    ∀ (pc pt : List Bool), (flip bind (N M eIn eOut).step)^[pc.length + 1]
      (some { l := some (.inr .cpP1), var := (M.initialState, none),
              stk := mk M [] pc pt yc [] r ic [] [] rr [] (fun _ => []) }) =
      some { l := some (.inr .cpP2), var := (M.initialState, none),
             stk := mk M [] [] (pc.reverse ++ pt) yc [] r ic [] [] rr [] (fun _ => []) } := by
  intro pc; induction pc with
  | nil =>
    intro pt; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro pt; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpP1), var := (M.initialState, none),
                stk := mk M [] (b :: bs) pt yc [] r ic [] [] rr [] (fun _ => []) }) =
        some { l := some (.inr .cpP1), var := (M.initialState, none),
               stk := mk M [] bs (b :: pt) yc [] r ic [] [] rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: pt)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_cpP2 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (yc r ic rr : List Bool) :
    ∀ (pt pc a : List Bool), (flip bind (N M eIn eOut).step)^[pt.length + 1]
      (some { l := some (.inr .cpP2), var := (M.initialState, none),
              stk := mk M [] pc pt yc [] r ic [] a rr [] (fun _ => []) }) =
      some { l := some (.inr .cpY1), var := (M.initialState, none),
             stk := mk M [] (pt.reverse ++ pc) [] yc [] r ic [] (pt.reverse ++ a) rr [] (fun _ => []) } := by
  intro pt; induction pt with
  | nil =>
    intro pc a; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro pc a; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpP2), var := (M.initialState, none),
                stk := mk M [] pc (b :: bs) yc [] r ic [] a rr [] (fun _ => []) }) =
        some { l := some (.inr .cpP2), var := (M.initialState, none),
               stk := mk M [] (b :: pc) bs yc [] r ic [] (b :: a) rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: pc) (b :: a)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_cpY1 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc r ic a rr : List Bool) :
    ∀ (yc yt : List Bool), (flip bind (N M eIn eOut).step)^[yc.length + 1]
      (some { l := some (.inr .cpY1), var := (M.initialState, none),
              stk := mk M [] pc [] yc yt r ic [] a rr [] (fun _ => []) }) =
      some { l := some (.inr .cpY2), var := (M.initialState, none),
             stk := mk M [] pc [] [] (yc.reverse ++ yt) r ic [] a rr [] (fun _ => []) } := by
  intro yc; induction yc with
  | nil =>
    intro yt; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro yt; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpY1), var := (M.initialState, none),
                stk := mk M [] pc [] (b :: bs) yt r ic [] a rr [] (fun _ => []) }) =
        some { l := some (.inr .cpY1), var := (M.initialState, none),
               stk := mk M [] pc [] bs (b :: yt) r ic [] a rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: yt)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_cpY2 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc r ic rr : List Bool) :
    ∀ (yt yc a : List Bool), (flip bind (N M eIn eOut).step)^[yt.length + 1]
      (some { l := some (.inr .cpY2), var := (M.initialState, none),
              stk := mk M [] pc [] yc yt r ic [] a rr [] (fun _ => []) }) =
      some { l := some (.inr .cpI1), var := (M.initialState, none),
             stk := mk M [] pc [] (yt.reverse ++ yc) [] r ic [] (yt.reverse ++ a) rr [] (fun _ => []) } := by
  intro yt; induction yt with
  | nil =>
    intro yc a; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | cons b bs ih =>
    intro yc a; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpY2), var := (M.initialState, none),
                stk := mk M [] pc [] yc (b :: bs) r ic [] a rr [] (fun _ => []) }) =
        some { l := some (.inr .cpY2), var := (M.initialState, none),
               stk := mk M [] pc [] (b :: yc) bs r ic [] (b :: a) rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih (b :: yc) (b :: a)]; simp [List.reverse_cons, List.append_assoc]

private lemma run_cpI1 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r rr : List Bool) :
    ∀ (ic t : ℕ) (a : List Bool), (flip bind (N M eIn eOut).step)^[ic + 1]
      (some { l := some (.inr .cpI1), var := (M.initialState, none),
              stk := mk M [] pc [] yc [] r (List.replicate ic true) (List.replicate t true) a rr [] (fun _ => []) }) =
      some { l := some (.inr .cpI2), var := (M.initialState, none),
             stk := mk M [] pc [] yc [] r [] (List.replicate (ic + t) true)
               ((bitEncode (List.replicate ic false)).reverse ++ a) rr [] (fun _ => []) } := by
  intro ic; induction ic with
  | zero =>
    intro t a; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> (simp [mk, update]; try rfl)
  | succ ic ih =>
    intro t a; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpI1), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] r (List.replicate (ic + 1) true) (List.replicate t true) a rr [] (fun _ => []) }) =
        some { l := some (.inr .cpI1), var := (M.initialState, none),
               stk := mk M [] pc [] yc [] r (List.replicate ic true) (List.replicate (t + 1) true)
                 (false :: false :: true :: a) rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (t + 1) (false :: false :: true :: a)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · simp [Nat.add_comm, Nat.add_left_comm]
    · have hrev : (bitEncode (List.replicate (ic + 1) false)).reverse =
          (bitEncode (List.replicate ic false)).reverse ++ [false, false, true] := by
        change (true :: false :: false :: bitEncode (List.replicate ic false)).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl

private lemma run_cpI2 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r a rr : List Bool) :
    ∀ (t ic : ℕ), (flip bind (N M eIn eOut).step)^[t + 1]
      (some { l := some (.inr .cpI2), var := (M.initialState, none),
              stk := mk M [] pc [] yc [] r (List.replicate ic true) (List.replicate t true) a rr [] (fun _ => []) }) =
      some { l := some (.inr .mvT), var := (M.initialState, none),
             stk := mk M [] pc [] yc [] r (List.replicate (t + ic + 1) true) [] a rr [] (fun _ => []) } := by
  intro t; induction t with
  | zero =>
    intro ic; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, update, List.replicate_succ]
  | succ t ih =>
    intro ic; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .cpI2), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] r (List.replicate ic true) (List.replicate (t + 1) true) a rr [] (fun _ => []) }) =
        some { l := some (.inr .cpI2), var := (M.initialState, none),
               stk := mk M [] pc [] yc [] r (List.replicate (ic + 1) true) (List.replicate t true) a rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
        simp [mk, update, List.replicate_succ]
    rw [h1, ih (ic + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_mvT (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r ic rr : List Bool) :
    ∀ (a : List Bool) (bs : List (M.Γ M.k₀)),
      (flip bind (N M eIn eOut).step)^[a.length + 1]
        (some { l := some (.inr .mvT), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] r ic [] a rr [] (update (fun _ => []) M.k₀ bs) }) =
        some (lC M eIn eOut pc yc r ic rr (initList M (a.reverse.map eIn.symm ++ bs))) := by
  intro a; induction a with
  | nil =>
    intro bs; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false, lC, initList]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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
    have h1 : flip bind (N M eIn eOut).step
        (some { l := some (.inr .mvT), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] r ic [] (b :: as) rr [] (update (fun _ => []) M.k₀ bs) }) =
        some { l := some (.inr .mvT), var := (M.initialState, none),
               stk := mk M [] pc [] yc [] r ic [] as rr [] (update (fun _ => []) M.k₀ (eIn.symm b :: bs)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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

private lemma step_afterT (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc r ic rr : List Bool) (res : Bool) :
    flip bind (N M eIn eOut).step
      (some (lC M eIn eOut pc yc r ic rr (haltList M [eOut.invFun res]))) =
      some { l := some (.inr .iLoop), var := (M.initialState, none),
             stk := mk M [] pc [] yc [] r ic [] [] (res :: rr) [] (fun _ => []) } := by
  have heq : eOut (eOut.invFun res) = res := eOut.apply_symm_apply res
  have hl : (haltList M [eOut.invFun res]).l = none := rfl
  have hstk : (haltList M [eOut.invFun res]).stk M.k₁ = [eOut.invFun res] := by simp [haltList]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC]
  rw [hl]
  dsimp only [N, prg, TM2.stepAux, mk]
  rw [hstk]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, heq, Option.getD_some]
  apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | s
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

private lemma run_finish (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pc yc ic rr : List Bool) :
    ∃ steps ≤ pc.length + yc.length + ic.length + rr.length + 4,
      (flip bind (N M eIn eOut).step)^[steps]
        (some { l := some (.inr .dP), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] [] ic [] [] rr [] (fun _ => []) }) =
        some (haltList (N M eIn eOut) (bitEncode rr.reverse)) := by
  have h1 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] l [] yc [] [] ic [] [] rr [] (fun _ => []) }) =
      some { l := some (.inr .dY), var := (M.initialState, none), stk := mk M [] [] [] yc [] [] ic [] [] rr [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] (b :: bs) [] yc [] [] ic [] [] rr [] (fun _ => []) }) =
          some { l := some (.inr .dP), var := (M.initialState, none), stk := mk M [] bs [] yc [] [] ic [] [] rr [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dY), var := (M.initialState, none), stk := mk M [] [] [] l [] [] ic [] [] rr [] (fun _ => []) }) =
      some { l := some (.inr .dI), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] ic [] [] rr [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dY), var := (M.initialState, none), stk := mk M [] [] [] (b :: bs) [] [] ic [] [] rr [] (fun _ => []) }) =
          some { l := some (.inr .dY), var := (M.initialState, none), stk := mk M [] [] [] bs [] [] ic [] [] rr [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dI), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] l [] [] rr [] (fun _ => []) }) =
      some { l := some (.inr .emitRes), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] rr [] (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .dI), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] (b :: bs) [] [] rr [] (fun _ => []) }) =
          some { l := some (.inr .dI), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] bs [] [] rr [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ (l o : List Bool), (flip bind (N M eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .emitRes), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] l o (fun _ => []) }) =
      some (haltList (N M eIn eOut) (bitEncode l.reverse ++ o)) := by
    intro l; induction l with
    | nil =>
      intro o; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond_false, haltList, List.reverse_nil]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> (simp [mk, update]; try rfl)
    | cons b bs ih =>
      intro o; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M eIn eOut).step
          (some { l := some (.inr .emitRes), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] (b :: bs) o (fun _ => []) }) =
          some { l := some (.inr .emitRes), var := (M.initialState, none), stk := mk M [] [] [] [] [] [] [] [] [] bs (true :: b :: false :: o) (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, Option.getD, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs, ih (true :: b :: false :: o)]
      congr 1; congr 1
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]; rfl
  refine ⟨(rr.length + 1) + (ic.length + 1) + (yc.length + 1) + (pc.length + 1), by omega, ?_⟩
  have h4' := h4 rr []
  simp only [List.append_nil] at h4'
  rw [Function.iterate_add_apply, h1 pc, Function.iterate_add_apply, h2 yc,
      Function.iterate_add_apply, h3 ic, h4']

private lemma run_iLoop (M : FinTM2) (T : Polynomial ℕ)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (test : ((List Bool × List Bool) × List Bool) → Bool)
    (hM : ∀ arg : (List Bool × List Bool) × List Bool,
      ∃ s ≤ T.eval (bitEncode arg).length,
        (flip bind M.step)^[s] (some (initList M ((bitEncode arg).map eIn.symm))) =
          some (haltList M [eOut.symm (test arg)]))
    (p : List Bool × List Bool) (y : List Bool) :
    ∀ (rem i : ℕ) (rr : List Bool), rem + i = y.length →
      ∃ steps ≤ (rem + 1) * (T.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) +
          3 * (delimit (bitEncode p)).length + 24 * y.length + 25) + rr.length,
        (flip bind (N M eIn eOut).step)^[steps]
          (some { l := some (.inr .iLoop), var := (M.initialState, none),
                  stk := mk M [] (delimit (bitEncode p)).reverse [] (bitEncode (delimit y)).reverse []
                    (List.replicate rem true) (List.replicate i true) [] [] rr [] (fun _ => []) }) =
          some (haltList (N M eIn eOut)
            (bitEncode (rr.reverse ++ (List.range rem).map fun k =>
              test (p, delimit y ++ List.replicate (i + k) false)))) := by
  intro rem; induction rem with
  | zero =>
    intro i rr hi
    have hstep : flip bind (N M eIn eOut).step
        (some { l := some (.inr .iLoop), var := (M.initialState, none),
                stk := mk M [] (delimit (bitEncode p)).reverse [] (bitEncode (delimit y)).reverse []
                  [] (List.replicate i true) [] [] rr [] (fun _ => []) }) =
        some { l := some (.inr .dP), var := (M.initialState, none),
               stk := mk M [] (delimit (bitEncode p)).reverse [] (bitEncode (delimit y)).reverse []
                 [] (List.replicate i true) [] [] rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    obtain ⟨sF, hsF, hrunF⟩ := run_finish M eIn eOut (delimit (bitEncode p)).reverse
      (bitEncode (delimit y)).reverse (List.replicate i true) rr
    have hyc_len : (bitEncode (delimit y)).reverse.length = 6 * y.length + 3 := by
      rw [List.length_reverse, len_bitEncode_list, len_delimit]; omega
    refine ⟨sF + 1, ?_, ?_⟩
    · simp only [List.length_reverse, List.length_replicate, hyc_len] at hsF; omega
    · simp only [List.replicate_zero, List.range_zero, List.map_nil, List.append_nil]
      rw [Function.iterate_add_apply, Function.iterate_one, hstep, hrunF]
  | succ rem ih =>
    intro i rr hi
    set pc := (delimit (bitEncode p)).reverse
    set yc := (bitEncode (delimit y)).reverse
    have hyc_len : yc.length = 6 * y.length + 3 := by
      simp only [yc, List.length_reverse, len_bitEncode_list, len_delimit]; omega
    set argi : (List Bool × List Bool) × List Bool := (p, delimit y ++ List.replicate i false)
    have harg_enc : (bitEncode (List.replicate i false)).reverse ++ (yc ++ pc) = (bitEncode argi).reverse := by
      change _ = (delimit (bitEncode p) ++ bitEncode (delimit y ++ List.replicate i false)).reverse
      rw [bitEncode_append, List.reverse_append, List.reverse_append, List.append_assoc]
    have harg_len : (bitEncode argi).length = (delimit (bitEncode p)).length + 6 * y.length + 3 + 3 * i := by
      change (delimit (bitEncode p) ++ bitEncode (delimit y ++ List.replicate i false)).length = _
      have hdy : (delimit y).length = 2 * y.length + 1 := len_delimit y
      rw [List.length_append, len_bitEncode_list, List.length_append, hdy, List.length_replicate]; omega
    have hstepI : flip bind (N M eIn eOut).step
        (some { l := some (.inr .iLoop), var := (M.initialState, none),
                stk := mk M [] pc [] yc [] (List.replicate (rem + 1) true) (List.replicate i true) [] [] rr [] (fun _ => []) }) =
        some { l := some (.inr .cpP1), var := (M.initialState, none),
               stk := mk M [] pc [] yc [] (List.replicate rem true) (List.replicate i true) [] [] rr [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    have hp1 := run_cpP1 M eIn eOut yc (List.replicate rem true) (List.replicate i true) rr pc []
    simp only [List.append_nil] at hp1
    have hp2 := run_cpP2 M eIn eOut yc (List.replicate rem true) (List.replicate i true) rr pc.reverse [] []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
    have hy1 := run_cpY1 M eIn eOut pc (List.replicate rem true) (List.replicate i true) pc rr yc []
    simp only [List.append_nil] at hy1
    have hy2 := run_cpY2 M eIn eOut pc (List.replicate rem true) (List.replicate i true) rr yc.reverse [] pc
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hy2
    have hi1 := run_cpI1 M eIn eOut pc yc (List.replicate rem true) rr i 0 (yc ++ pc)
    simp only [List.replicate_zero, Nat.add_zero, harg_enc] at hi1
    have hi2 := run_cpI2 M eIn eOut pc yc (List.replicate rem true) (bitEncode argi).reverse rr i 0
    simp only [List.replicate_zero, Nat.add_zero] at hi2
    have hmv := run_mvT M eIn eOut pc yc (List.replicate rem true) (List.replicate (i + 1) true) rr (bitEncode argi).reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
    have hupd0 : update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ [] = fun _ => [] := by
      funext k; by_cases hk : k = M.k₀
      · subst hk; simp [update]
      · simp [update, hk]
    rw [hupd0] at hmv
    obtain ⟨sM, hsM, hrunM⟩ := hM argi
    have hrunMN := iter_lC M eIn eOut pc yc (List.replicate rem true) (List.replicate (i + 1) true) rr sM _ _ hrunM
    have hafter := step_afterT M eIn eOut pc yc (List.replicate rem true) (List.replicate (i + 1) true) rr (test argi)
    obtain ⟨sRest, hsRest, hrunRest⟩ := ih (i + 1) (test argi :: rr) (by omega)
    have hT_le : T.eval (bitEncode argi).length ≤ T.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) :=
      eval_mono_nat T (by rw [harg_len]; omega)
    set iterCost := 1 + sM + ((bitEncode argi).length + 1) + (i + 1) + (i + 1) +
      (yc.length + 1) + (yc.length + 1) + (pc.length + 1) + (pc.length + 1) + 1
    refine ⟨sRest + iterCost, ?_, ?_⟩
    · simp only [iterCost, pc, List.length_reverse, hyc_len, List.length_cons] at hsRest ⊢
      have hrw : (rem + 1 + 1) * (T.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) +
          3 * (delimit (bitEncode p)).length + 24 * y.length + 25) =
          (rem + 1) * (T.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) +
          3 * (delimit (bitEncode p)).length + 24 * y.length + 25) +
          (T.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) +
          3 * (delimit (bitEncode p)).length + 24 * y.length + 25) := by ring
      omega
    · have hreach : (flip bind (N M eIn eOut).step)^[iterCost]
          (some { l := some (.inr .iLoop), var := (M.initialState, none),
                  stk := mk M [] pc [] yc [] (List.replicate (rem + 1) true) (List.replicate i true) [] [] rr [] (fun _ => []) }) =
          some { l := some (.inr .iLoop), var := (M.initialState, none),
                 stk := mk M [] pc [] yc [] (List.replicate rem true) (List.replicate (i + 1) true) [] [] (test argi :: rr) [] (fun _ => []) } := by
        simp only [iterCost]
        rw [Function.iterate_add_apply, Function.iterate_one, hstepI,
            Function.iterate_add_apply, hp1, Function.iterate_add_apply, hp2,
            Function.iterate_add_apply, hy1, Function.iterate_add_apply, hy2,
            Function.iterate_add_apply, hi1, Function.iterate_add_apply, hi2,
            Function.iterate_add_apply, hmv, Function.iterate_add_apply, hrunMN,
            Function.iterate_one]
        exact hafter
      rw [Function.iterate_add_apply, hreach, hrunRest]
      congr 1; congr 1; congr 1
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
      simp only [Nat.add_zero, List.singleton_append, Function.comp_def, argi]
      congr 1; congr 1; congr 1; funext k
      have hk : i + k.succ = i + 1 + k := by omega
      rw [hk]

theorem isPolyTime_invFun (test : ((List Bool × List Bool) × List Bool) → Bool)
    (htest : IsPolyTime test) : IsPolyTime (invFun test) := by
  obtain ⟨M⟩ := htest
  let M' := N M.tm M.inputAlphabet M.outputAlphabet
  let T1 : Polynomial ℕ := M.time.comp (10 * Polynomial.X + 3)
  let Ptot : Polynomial ℕ := (Polynomial.X + 1) * (T1 + 30 * Polynomial.X + 25) + 10 * Polynomial.X + 20
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Ptot
    outputsFun := fun py => ?_
  }⟩
  rcases py with ⟨p, y⟩
  suffices hEx : ∃ s ≤ Ptot.eval (bitEncode (p, y)).length,
      (flip bind M'.step)^[s] (some (initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (p, y))))) =
        some (haltList M' (List.map (Equiv.refl Bool).invFun (bitEncode (invFun test (p, y))))) by
    exact Classical.choice (let ⟨s, hle, hs⟩ := hEx; ⟨⟨⟨s, hs⟩, hle⟩⟩)
  set L := (bitEncode (p, y)).length
  have hL_eq : L = (delimit (bitEncode p)).length + 3 * y.length := by
    change (delimit (bitEncode p) ++ bitEncode y).length = _
    rw [List.length_append, len_bitEncode_list]
  have hp_le : (delimit (bitEncode p)).length ≤ L := by omega
  have hy_le : y.length ≤ L := by omega
  have hPtot : Ptot.eval L = (L + 1) * (M.time.eval (10 * L + 3) + 30 * L + 25) + 10 * L + 20 := by
    simp [Ptot, T1, Polynomial.eval_comp]
  have hinit : initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (p, y))) =
      { l := some (.inr .pp), var := (M.tm.initialState, none),
        stk := mk M.tm (delimit (bitEncode p) ++ bitEncode y) [] [] [] [] [] [] [] [] [] [] (fun _ => []) } := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Equiv.invFun_as_coe, List.map_id, initList, M', N]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  rw [hinit]
  have hM' : ∀ arg : (List Bool × List Bool) × List Bool,
      ∃ s ≤ M.time.eval (bitEncode arg).length,
        (flip bind M.tm.step)^[s] (some (initList M.tm ((bitEncode arg).map M.inputAlphabet.symm))) =
          some (haltList M.tm [M.outputAlphabet.symm (test arg)]) := by
    intro arg; obtain ⟨⟨s, hs⟩, hle⟩ := M.outputsFun arg; exact ⟨s, hle, hs⟩
  have hpp := run_pp M.tm M.inputAlphabet M.outputAlphabet (bitEncode p) (bitEncode y) []
  simp only [List.append_nil] at hpp
  have hpy := run_py M.tm M.inputAlphabet M.outputAlphabet y (delimit (bitEncode p)).reverse [] 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hpy
  obtain ⟨sLoop, hsLoop, hrunLoop⟩ := run_iLoop M.tm M.time M.inputAlphabet M.outputAlphabet test hM' p y
    y.length 0 [] (by omega)
  simp only [List.replicate_zero, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] at hsLoop hrunLoop
  have hT_le : M.time.eval ((delimit (bitEncode p)).length + 9 * y.length + 3) ≤ M.time.eval (10 * L + 3) :=
    eval_mono_nat M.time (by omega)
  have hsLoop_le : sLoop ≤ (L + 1) * (M.time.eval (10 * L + 3) + 30 * L + 25) :=
    le_trans hsLoop (Nat.mul_le_mul (by omega) (by omega))
  have hbp_le : (bitEncode p).length ≤ L := by
    have : (delimit (bitEncode p)).length = 2 * (bitEncode p).length + 1 := len_delimit _
    omega
  refine ⟨sLoop + (y.length + 1) + ((bitEncode p).length + 1), ?_, ?_⟩
  · rw [hPtot]; omega
  · rw [Function.iterate_add_apply, hpp, Function.iterate_add_apply, hpy, hrunLoop]
    simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, invFun, Nat.zero_add]
    erw [List.map_id]

end InvM

private lemma map_range_getElem?_eq (x : List Bool) :
    (List.range x.length).map (fun i => x[i]?.getD false) = x := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hx : i < x.length := by simpa using hi
    simp [List.getElem?_eq_getElem hx]

theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1.H2 := by
  intro f hf hinj hlen
  refine ⟨relFun f, VerR.isPolyTime_relFun f hf hlen, ?_⟩
  intro test htest hcorr
  refine ⟨invFun test, InvM.isPolyTime_invFun test htest, ?_⟩
  intro t ht x hx
  simp only [invFun, hlen x]
  have hmap : (List.range x.length).map (fun i =>
      test ((List.replicate t false, List.replicate (2 ^ t) false),
        delimit (f x) ++ List.replicate i false)) =
      (List.range x.length).map (fun i => x[i]?.getD false) := by
    apply List.map_congr_left
    intro i hi
    have hil : i < x.length := List.mem_range.mp hi
    set u := delimit (f x) ++ List.replicate i false
    have hu_len : u.length = 2 * x.length + 1 + i := by
      simp only [u, List.length_append, len_delimit, hlen x, List.length_replicate]
    have h3u : 3 * u.length ≤ t ^ 4 := by omega
    have hiff := hcorr t ht u h3u
    have hund : undelimit u = some (f x, List.replicate i false) := by
      simp only [u]
      have hgen : ∀ (a b : List Bool), undelimit (delimit a ++ b) = some (a, b) := by
        intro a; induction a with
        | nil => intro b; rfl
        | cons c cs ih => intro b; simp [delimit, undelimit, ih]
      exact hgen (f x) (List.replicate i false)
    cases hbit : x[i]?.getD false with
    | true =>
      apply hiff.mpr
      refine ⟨x, by omega, ?_⟩
      simp [relFun, hund, hbit]
    | false =>
      cases htv : test ((List.replicate t false, List.replicate (2 ^ t) false), u) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨w, _, hrel⟩ := hiff.mp htv
        simp only [relFun, hund, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hrel
        have hwx : w = x := hinj hrel.1
        rw [hwx, hbit] at hrel
        exact Bool.false_ne_true hrel.2
  rw [hmap]
  exact map_range_getElem?_eq x

end OMA.PneNPR2H3R4H1R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1.H2 :=
  OMA.PneNPR2H3R4H1R1H2.solution

