import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1

-- Step ComplexityTheory.NP_ne_coNP.R2.H2.R1.H2: Padded NE verifier is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.NPnecoNPR2H2R1H2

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
    (∃ x S, u = delimit x ++ S ∧ undelimit u = some (x, S)) ∨
    (undelimit u = none ∧ ∃ x, u = dPref x ∨ u = dPref x ++ [true]) := by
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
          rcases ih r₂.length hlt r₂ rfl with ⟨x, S, rfl, hu⟩ | ⟨hu, x, rfl | rfl⟩
          · refine Or.inl ⟨b₂ :: x, S, rfl, ?_⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: x, Or.inl rfl⟩
            simp [undelimit, hu]
          · refine Or.inr ⟨?_, b₂ :: x, Or.inr rfl⟩
            simp [undelimit, hu]

private inductive Aux
  | inp | acc | eStk | pLen | pCopy | wLen | half
  deriving DecidableEq

private instance : Fintype Aux :=
  ⟨{.inp, .acc, .eStk, .pLen, .pCopy, .wLen, .half},
    by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp⟩

private inductive Ph
  | px | ppad | pw | cmpW | drainPC | powLoop | halve | restP | mvM
  | dInp | dAcc | dE | dP | dPC | dW | dH
  deriving DecidableEq

private def phEquiv : Ph ≃ Fin 16 where
  toFun
    | .px => 0
    | .ppad => 1
    | .pw => 2
    | .cmpW => 3
    | .drainPC => 4
    | .powLoop => 5
    | .halve => 6
    | .restP => 7
    | .mvM => 8
    | .dInp => 9
    | .dAcc => 10
    | .dE => 11
    | .dP => 12
    | .dPC => 13
    | .dW => 14
    | .dH => 15
  invFun
    | ⟨0, _⟩ => .px
    | ⟨1, _⟩ => .ppad
    | ⟨2, _⟩ => .pw
    | ⟨3, _⟩ => .cmpW
    | ⟨4, _⟩ => .drainPC
    | ⟨5, _⟩ => .powLoop
    | ⟨6, _⟩ => .halve
    | ⟨7, _⟩ => .restP
    | ⟨8, _⟩ => .mvM
    | ⟨9, _⟩ => .dInp
    | ⟨10, _⟩ => .dAcc
    | ⟨11, _⟩ => .dE
    | ⟨12, _⟩ => .dP
    | ⟨13, _⟩ => .dPC
    | ⟨14, _⟩ => .dW
    | ⟨15, _⟩ => .dH
    | ⟨_ + 16, h⟩ => absurd h (by omega)
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private instance : Fintype Ph :=
  Fintype.ofEquiv _ phEquiv.symm

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private def lS (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f s => .push (.inr k) (fun v => f v.1) (lS M s)
  | .peek k f s => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .pop k f s => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M s)
  | .load f s => .load (fun v => (f v.1, v.2)) (lS M s)
  | .branch f s₁ s₂ => .branch (fun v => f v.1) (lS M s₁) (lS M s₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

private def pushMany (M : FinTM2) (k : Aux) :
    ℕ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool) →
    TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushMany M k n s)

private def prg (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .px =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.pop (.inl .inp) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2 == some true)
              (.pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v o => (v.1, o)) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .pop (.inl .inp) (fun v _ => v) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun v => v.2.getD false) <|
               .push (.inl .acc) (fun _ => true) <|
               .push (.inl .acc) (fun _ => false) <|
               pushMany M .eStk c
                 (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .px))
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
           (.push (.inl .acc) (fun _ => false) <|
            pushMany M .eStk c
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .ppad)))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp)
  | .inr .ppad =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v o => (v.1, o)) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .pop (.inl .inp) (fun v _ => v) <|
         .branch (fun v => v.2 == some true)
           (.push (.inl .pLen) (fun _ => true) <|
            .push (.inl .pCopy) (fun _ => true) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .ppad)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .pw)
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
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cmpW)
  | .inr .cmpW =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .pCopy) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .cmpW)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainPC)
  | .inr .drainPC =>
    .pop (.inl .pCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainPC)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .powLoop)
  | .inr .powLoop =>
    .pop (.inl .eStk) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .halve)
        (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
            .branch (fun v => v.2.isSome)
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp)
              (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .mvM))
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
  | .inr .halve =>
    .pop (.inl .pLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.pop (.inl .pLen) (fun v o => (v.1, o)) <|
         .branch (fun v => v.2.isSome)
           (.push (.inl .half) (fun _ => true) <|
            .load (fun v => (v.1, none)) <|
            .goto fun _ => .inr .halve)
           (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dInp))
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .restP)
  | .inr .restP =>
    .pop (.inl .half) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .pLen) (fun _ => true) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .restP)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .powLoop)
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
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dPC)
  | .inr .dPC =>
    .pop (.inl .pCopy) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dPC)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dW)
  | .inr .dW =>
    .pop (.inl .wLen) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dW)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dH)
  | .inr .dH =>
    .pop (.inl .half) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .dH)
        (.push (.inr M.k₁) (fun _ => eOut.symm false) <|
         .load (fun v => (v.1, none)) <|
         .halt)

private def N (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .px
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M c eIn eOut }

private def mk (M : FinTM2) (i a e pl pc wl h : List Bool)
    (S : ∀ k : M.K, List (M.Γ k)) : ∀ s : Aux ⊕ M.K, List (G M s)
  | .inl .inp => i
  | .inl .acc => a
  | .inl .eStk => e
  | .inl .pLen => pl
  | .inl .pCopy => pc
  | .inl .wLen => wl
  | .inl .half => h
  | .inr k => S k

private def lC (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (cfg : M.Cfg) : (N M c eIn eOut).Cfg where
  l := cfg.l.map Sum.inl
  var := (cfg.var, none)
  stk := mk M [] [] [] [] [] [] [] cfg.stk

private lemma stepAux_lS (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (lS M s) (v, none) (mk M [] [] [] [] [] [] [] S) =
      lC M c eIn eOut (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    dsimp only [lS, TM2.stepAux, mk]
    have hstk : update (mk M [] [] [] [] [] [] [] S) (.inr k) (f v :: S k) =
        mk M [] [] [] [] [] [] [] (update S k (f v :: S k)) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _) | x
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
    have hstk : update (mk M [] [] [] [] [] [] [] S) (.inr k) (S k).tail =
        mk M [] [] [] [] [] [] [] (update S k (S k).tail) := by
      funext x
      rcases x with (_ | _ | _ | _ | _ | _ | _) | x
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

private lemma iter_lC (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (t : ℕ) (cfg cfg' : M.Cfg),
      (flip bind M.step)^[t] (some cfg) = some cfg' →
      (flip bind (N M c eIn eOut).step)^[t] (some (lC M c eIn eOut cfg)) =
        some (lC M c eIn eOut cfg') := by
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
      have hstepN : flip bind (N M c eIn eOut).step (some (lC M c eIn eOut ⟨some l, var, stk⟩)) =
          some (lC M c eIn eOut (TM2.stepAux (M.m l) var stk)) := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, lC, N, prg, Option.map]
        exact congrArg some (stepAux_lS M c eIn eOut (M.m l) var stk)
      rw [hstep] at h; rw [hstepN]; exact ih _ _ h

private lemma stepAux_pushMany (M : FinTM2) (i a e pl pc wl h : List Bool)
    (S : ∀ k : M.K, List (M.Γ k)) (v : M.σ × Option Bool) (m : ℕ)
    (s : TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)) :
    TM2.stepAux (pushMany M .eStk m s) v (mk M i a e pl pc wl h S) =
      TM2.stepAux s v (mk M i a (List.replicate m true ++ e) pl pc wl h S) := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    simp only [pushMany, TM2.stepAux, mk]
    have hstk : update (mk M i a e pl pc wl h S) (.inl .eStk) (true :: e) =
        mk M i a (true :: e) pl pc wl h S := by
      funext x; rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [hstk, ih (true :: e)]
    congr 1; funext x
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, List.replicate_succ', List.append_assoc]

private lemma run_px_dPref (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x rest a : List Bool) (e : ℕ) :
    (flip bind (N M c eIn eOut).step)^[x.length]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (dPref (bitEncode (dPref x)) ++ rest) a (List.replicate e true) [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .px), var := (M.initialState, none),
             stk := mk M rest ((dPref (bitEncode x)).reverse ++ a)
               (List.replicate (e + c * x.length) true) [] [] [] [] (fun _ => []) } := by
  induction x generalizing a e with
  | nil => simp [dPref]; rfl
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hpref : dPref (bitEncode (dPref (b :: xs))) ++ rest =
        true :: true :: true :: true :: true :: false ::
        true :: true :: true :: b :: true :: false ::
        (dPref (bitEncode (dPref xs)) ++ rest) := rfl
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .px), var := (M.initialState, none),
                stk := mk M (dPref (bitEncode (dPref (b :: xs))) ++ rest) a (List.replicate e true) [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .px), var := (M.initialState, none),
               stk := mk M (dPref (bitEncode (dPref xs)) ++ rest)
                 (false :: true :: b :: true :: true :: true :: a)
                 (List.replicate (e + c) true) [] [] [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
      simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
        List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some
      refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M (dPref (bitEncode (dPref xs)) ++ rest)
        (false :: true :: b :: true :: true :: true :: a) (List.replicate e true) [] [] [] [] (fun _ => []))).trans ?_
      · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      · erw [stepAux_pushMany]
        dsimp only [TM2.stepAux]
        apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _
        all_goals simp only [mk]
        rw [← List.replicate_add, Nat.add_comm]
    rw [h1, ih _ (e + c)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (dPref (bitEncode (b :: xs))).reverse =
          (dPref (bitEncode xs)).reverse ++ [false, true, b, true, true, true] := by
        change (true :: true :: true :: b :: true :: false :: dPref (bitEncode xs)).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl
    · have hring : e + c + c * xs.length = e + c * (xs.length + 1) := by ring
      rw [hring]

private lemma run_px_ok (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (x pad w : List Bool) :
    (flip bind (N M c eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (bitEncode (delimit x ++ pad, w)) [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .ppad), var := (M.initialState, none),
             stk := mk M (delimit (bitEncode pad) ++ bitEncode w) (delimit (bitEncode x)).reverse
               (List.replicate (c * x.length + c) true) [] [] [] [] (fun _ => []) } := by
  have henc : bitEncode (delimit x ++ pad, w) =
      dPref (bitEncode (dPref x)) ++
      (true :: true :: true :: false :: true :: false :: (delimit (bitEncode pad) ++ bitEncode w)) := by
    change delimit (bitEncode (delimit x ++ pad)) ++ bitEncode w = _
    have hdx : delimit x = dPref x ++ [false] := by
      rw [← List.append_nil x, delimit_append]; simp [delimit]
    rw [bitEncode_append, delimit_append, hdx, bitEncode_append, dPref_append,
      List.append_assoc, List.append_assoc]; rfl
  rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
  have h0 := run_px_dPref M c eIn eOut x
    (true :: true :: true :: false :: true :: false :: (delimit (bitEncode pad) ++ bitEncode w)) [] 0
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
  rw [h0]
  dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux, mk]
  simp only [update_self, update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
    List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
  apply congrArg some
  refine (congrArg (TM2.stepAux _ _) (?_ : _ = mk M (delimit (bitEncode pad) ++ bitEncode w)
    (false :: (dPref (bitEncode x)).reverse) (List.replicate (c * x.length) true) [] [] [] [] (fun _ => []))).trans ?_
  · funext s; rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  · erw [stepAux_pushMany]
    dsimp only [TM2.stepAux]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hd : delimit (bitEncode x) = dPref (bitEncode x) ++ [false] := by
        rw [← List.append_nil (bitEncode x), delimit_append]; simp [delimit]
      rw [hd, List.reverse_append]; rfl
    · rw [← List.replicate_add, Nat.add_comm]

private lemma run_px_none (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (u w x : List Bool) (hu : u = dPref x ∨ u = dPref x ++ [true]) :
    (flip bind (N M c eIn eOut).step)^[x.length + 1]
      (some { l := some (.inr .px), var := (M.initialState, none),
              stk := mk M (bitEncode (u, w)) [] [] [] [] [] [] (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none),
             stk := mk M (bitEncode w) (dPref (bitEncode x)).reverse
               (List.replicate (c * x.length) true) [] [] [] [] (fun _ => []) } := by
  rcases hu with rfl | rfl
  · have henc : bitEncode (dPref x, w) = dPref (bitEncode (dPref x)) ++ (false :: bitEncode w) := by
      change delimit (bitEncode (dPref x)) ++ bitEncode w = _
      have hd : delimit (bitEncode (dPref x)) = dPref (bitEncode (dPref x)) ++ [false] := by
        rw [← List.append_nil (bitEncode (dPref x)), delimit_append]; simp [delimit]
      rw [hd, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_px_dPref M c eIn eOut x (false :: bitEncode w) [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  · have henc : bitEncode (dPref x ++ [true], w) =
        dPref (bitEncode (dPref x)) ++
        (true :: true :: true :: true :: true :: false :: false :: bitEncode w) := by
      change delimit (bitEncode (dPref x ++ [true])) ++ bitEncode w = _
      rw [bitEncode_append, delimit_append, List.append_assoc]; rfl
    rw [henc, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
    have h0 := run_px_dPref M c eIn eOut x
      (true :: true :: true :: true :: true :: false :: false :: bitEncode w) [] 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at h0
    rw [h0]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]

private lemma run_ppad_allTrue (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (rest a e : List Bool) :
    ∀ (k pl pc : ℕ), (flip bind (N M c eIn eOut).step)^[k + 1]
      (some { l := some (.inr .ppad), var := (M.initialState, none),
              stk := mk M (delimit (bitEncode (List.replicate k true)) ++ rest) a e
                (List.replicate pl true) (List.replicate pc true) [] [] (fun _ => []) }) =
      some { l := some (.inr .pw), var := (M.initialState, none),
             stk := mk M rest a e (List.replicate (k + pl) true) (List.replicate (k + pc) true) [] [] (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro pl pc; rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    have hnil : delimit (bitEncode (List.replicate 0 true)) ++ rest = false :: rest := rfl
    rw [hnil]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Bool.false_eq_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro pl pc; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have hpref : delimit (bitEncode (List.replicate (k + 1) true)) ++ rest =
        true :: true :: true :: true :: true :: false ::
        (delimit (bitEncode (List.replicate k true)) ++ rest) := rfl
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .ppad), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode (List.replicate (k + 1) true)) ++ rest) a e
                  (List.replicate pl true) (List.replicate pc true) [] [] (fun _ => []) }) =
        some { l := some (.inr .ppad), var := (M.initialState, none),
               stk := mk M (delimit (bitEncode (List.replicate k true)) ++ rest) a e
                 (List.replicate (pl + 1) true) (List.replicate (pc + 1) true) [] [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (pl + 1) (pc + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_ppad_hasFalse (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (pad rest a e : List Bool) (hnot : pad ≠ List.replicate pad.length true) :
    ∃ (steps : ℕ) (i' pl' pc' : List Bool),
      steps ≤ pad.length + 1 ∧ i'.length ≤ 6 * pad.length + 1 + rest.length ∧
      pl'.length ≤ pad.length ∧ pc'.length ≤ pad.length ∧
      (flip bind (N M c eIn eOut).step)^[steps]
        (some { l := some (.inr .ppad), var := (M.initialState, none),
                stk := mk M (delimit (bitEncode pad) ++ rest) a e [] [] [] [] (fun _ => []) }) =
        some { l := some (.inr .dInp), var := (M.initialState, none),
               stk := mk M i' a e pl' pc' [] [] (fun _ => []) } := by
  have hgen : ∀ (p : List Bool) (pl pc : ℕ), p ≠ List.replicate p.length true →
      ∃ (steps : ℕ) (i' pl' pc' : List Bool),
        steps ≤ p.length ∧ i'.length ≤ 6 * p.length + 1 + rest.length ∧
        pl'.length ≤ p.length + pl ∧ pc'.length ≤ p.length + pc ∧
        (flip bind (N M c eIn eOut).step)^[steps]
          (some { l := some (.inr .ppad), var := (M.initialState, none),
                  stk := mk M (delimit (bitEncode p) ++ rest) a e
                    (List.replicate pl true) (List.replicate pc true) [] [] (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none),
                 stk := mk M i' a e pl' pc' [] [] (fun _ => []) } := by
    intro p; induction p with
    | nil => intro _ _ h; exact absurd rfl h
    | cons b bs ih =>
      intro pl pc hne
      cases b with
      | false =>
        refine ⟨1, delimit (bitEncode bs) ++ rest, List.replicate pl true, List.replicate pc true,
          by simp, ?_, by simp, by simp, ?_⟩
        · rw [List.length_append, len_delimit, len_bitEncode_list]; simp; omega
        · rw [Function.iterate_one]
          have hpref : delimit (bitEncode (false :: bs)) ++ rest =
              true :: true :: true :: false :: true :: false :: (delimit (bitEncode bs) ++ rest) := rfl
          rw [hpref]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.head?, List.tail, beq_self_eq_true, Bool.false_eq_true, cond_true, cond_false]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      | true =>
        have hne' : bs ≠ List.replicate bs.length true := by
          intro heq; apply hne; rw [List.length_cons, List.replicate_succ, ← heq]
        obtain ⟨s, i', pl', pc', hs, hi', hpl', hpc', hrun⟩ := ih (pl + 1) (pc + 1) hne'
        refine ⟨s + 1, i', pl', pc', by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
        rw [Function.iterate_succ_apply]
        have hpref : delimit (bitEncode (true :: bs)) ++ rest =
            true :: true :: true :: true :: true :: false :: (delimit (bitEncode bs) ++ rest) := rfl
        have h1 : flip bind (N M c eIn eOut).step
            (some { l := some (.inr .ppad), var := (M.initialState, none),
                    stk := mk M (delimit (bitEncode (true :: bs)) ++ rest) a e
                      (List.replicate pl true) (List.replicate pc true) [] [] (fun _ => []) }) =
            some { l := some (.inr .ppad), var := (M.initialState, none),
                   stk := mk M (delimit (bitEncode bs) ++ rest) a e
                     (List.replicate (pl + 1) true) (List.replicate (pc + 1) true) [] [] (fun _ => []) } := by
          rw [hpref]
          dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
            mk, List.head?, List.tail, beq_self_eq_true, cond_true]
          apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
          rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
        rw [h1]; exact hrun
  obtain ⟨s, i', pl', pc', hs, hi', hpl', hpc', hrun⟩ := hgen pad 0 0 hnot
  exact ⟨s, i', pl', pc', by omega, hi', by omega, by omega, hrun⟩

private lemma run_pw (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (w a e pl pc : List Bool) (wl : ℕ) :
    (flip bind (N M c eIn eOut).step)^[w.length + 1]
      (some { l := some (.inr .pw), var := (M.initialState, none),
              stk := mk M (bitEncode w) a e pl pc (List.replicate wl true) [] (fun _ => []) }) =
      some { l := some (.inr .cmpW), var := (M.initialState, none),
             stk := mk M [] ((bitEncode w).reverse ++ a) e pl pc
               (List.replicate (wl + w.length) true) [] (fun _ => []) } := by
  induction w generalizing a wl with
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
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .pw), var := (M.initialState, none),
                stk := mk M (bitEncode (b :: bs)) a e pl pc (List.replicate wl true) [] (fun _ => []) }) =
        some { l := some (.inr .pw), var := (M.initialState, none),
               stk := mk M (bitEncode bs) (false :: b :: true :: a) e pl pc
                 (List.replicate (wl + 1) true) [] (fun _ => []) } := by
      rw [hpref]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.getD, beq_self_eq_true, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (false :: b :: true :: a) (wl + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _
    all_goals simp only [mk]
    · have hrev : (bitEncode (b :: bs)).reverse = (bitEncode bs).reverse ++ [false, b, true] := by
        change (true :: b :: false :: bitEncode bs).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, List.append_assoc]; rfl
    · simp [Nat.add_comm, Nat.add_left_comm]

private lemma run_cmpW_le (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e pl : List Bool) :
    ∀ (wl pc : ℕ), wl ≤ pc →
      (flip bind (N M c eIn eOut).step)^[wl + 1]
        (some { l := some (.inr .cmpW), var := (M.initialState, none),
                stk := mk M [] a e pl (List.replicate pc true) (List.replicate wl true) [] (fun _ => []) }) =
        some { l := some (.inr .drainPC), var := (M.initialState, none),
               stk := mk M [] a e pl (List.replicate (pc - wl) true) [] [] (fun _ => []) } := by
  intro wl; induction wl with
  | zero =>
    intro pc _; rw [Nat.zero_add, Nat.sub_zero, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ wl ih =>
    intro pc hle; cases pc with
    | zero => omega
    | succ pc =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .cmpW), var := (M.initialState, none),
                  stk := mk M [] a e pl (List.replicate (pc + 1) true) (List.replicate (wl + 1) true) [] (fun _ => []) }) =
          some { l := some (.inr .cmpW), var := (M.initialState, none),
                 stk := mk M [] a e pl (List.replicate pc true) (List.replicate wl true) [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih pc (by omega)

private lemma run_cmpW_gt (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e pl : List Bool) :
    ∀ (pc wl : ℕ), pc < wl →
      (flip bind (N M c eIn eOut).step)^[pc + 1]
        (some { l := some (.inr .cmpW), var := (M.initialState, none),
                stk := mk M [] a e pl (List.replicate pc true) (List.replicate wl true) [] (fun _ => []) }) =
        some { l := some (.inr .dInp), var := (M.initialState, none),
               stk := mk M [] a e pl [] (List.replicate (wl - pc - 1) true) [] (fun _ => []) } := by
  intro pc; induction pc with
  | zero =>
    intro wl hlt; cases wl with
    | zero => omega
    | succ wl =>
      rw [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
        cond_true, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ pc ih =>
    intro wl hlt; cases wl with
    | zero => omega
    | succ wl =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Nat.succ_sub_succ]
      have h1 : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .cmpW), var := (M.initialState, none),
                  stk := mk M [] a e pl (List.replicate (pc + 1) true) (List.replicate (wl + 1) true) [] (fun _ => []) }) =
          some { l := some (.inr .cmpW), var := (M.initialState, none),
                 stk := mk M [] a e pl (List.replicate pc true) (List.replicate wl true) [] (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [h1]; exact ih wl (by omega)

private lemma run_drainPC (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e pl : List Bool) (pc : ℕ) :
    (flip bind (N M c eIn eOut).step)^[pc + 1]
      (some { l := some (.inr .drainPC), var := (M.initialState, none),
              stk := mk M [] a e pl (List.replicate pc true) [] [] (fun _ => []) }) =
      some { l := some (.inr .powLoop), var := (M.initialState, none),
             stk := mk M [] a e pl [] [] [] (fun _ => []) } := by
  induction pc with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ pc ih =>
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .drainPC), var := (M.initialState, none),
                stk := mk M [] a e pl (List.replicate (pc + 1) true) [] [] (fun _ => []) }) =
        some { l := some (.inr .drainPC), var := (M.initialState, none),
               stk := mk M [] a e pl (List.replicate pc true) [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    rw [h1]; exact ih

private lemma run_halve_even (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e : List Bool) :
    ∀ (k h : ℕ), (flip bind (N M c eIn eOut).step)^[k + 1]
      (some { l := some (.inr .halve), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate (2 * k) true) [] [] (List.replicate h true) (fun _ => []) }) =
      some { l := some (.inr .restP), var := (M.initialState, none),
             stk := mk M [] a e [] [] [] (List.replicate (k + h) true) (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro h; rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro h; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h2k : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .halve), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate (2 * (k + 1)) true) [] [] (List.replicate h true) (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (2 * k) true) [] [] (List.replicate (h + 1) true) (fun _ => []) } := by
      rw [h2k]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (h + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_halve_odd (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e : List Bool) :
    ∀ (k h : ℕ), (flip bind (N M c eIn eOut).step)^[k + 1]
      (some { l := some (.inr .halve), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate (2 * k + 1) true) [] [] (List.replicate h true) (fun _ => []) }) =
      some { l := some (.inr .dInp), var := (M.initialState, none),
             stk := mk M [] a e [] [] [] (List.replicate (k + h) true) (fun _ => []) } := by
  intro k; induction k with
  | zero =>
    intro h; rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_succ, List.replicate_zero, List.head?, List.tail, Option.isSome,
      cond_true, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ k ih =>
    intro h; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .halve), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate (2 * (k + 1) + 1) true) [] [] (List.replicate h true) (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (2 * k + 1) true) [] [] (List.replicate (h + 1) true) (fun _ => []) } := by
      rw [h2k]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (h + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_restP (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a e : List Bool) :
    ∀ (h pl : ℕ), (flip bind (N M c eIn eOut).step)^[h + 1]
      (some { l := some (.inr .restP), var := (M.initialState, none),
              stk := mk M [] a e (List.replicate pl true) [] [] (List.replicate h true) (fun _ => []) }) =
      some { l := some (.inr .powLoop), var := (M.initialState, none),
             stk := mk M [] a e (List.replicate (h + pl) true) [] [] [] (fun _ => []) } := by
  intro h; induction h with
  | zero =>
    intro pl; rw [Nat.zero_add, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ h ih =>
    intro pl; rw [Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .restP), var := (M.initialState, none),
                stk := mk M [] a e (List.replicate pl true) [] [] (List.replicate (h + 1) true) (fun _ => []) }) =
        some { l := some (.inr .restP), var := (M.initialState, none),
               stk := mk M [] a e (List.replicate (pl + 1) true) [] [] (List.replicate h true) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update, List.replicate_succ]
    rw [h1, ih (pl + 1)]
    congr 1; congr 1; funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;>
      simp [mk, Nat.add_comm, Nat.add_left_comm]

private lemma run_powLoop (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (a : List Bool) :
    ∀ (e pl : ℕ),
      (pl = 2 ^ e →
        ∃ steps ≤ 2 * pl + 3 * e + 1,
          (flip bind (N M c eIn eOut).step)^[steps]
            (some { l := some (.inr .powLoop), var := (M.initialState, none),
                    stk := mk M [] a (List.replicate e true) (List.replicate pl true) [] [] [] (fun _ => []) }) =
            some { l := some (.inr .mvM), var := (M.initialState, none),
                   stk := mk M [] a [] [] [] [] [] (fun _ => []) }) ∧
      (pl ≠ 2 ^ e →
        ∃ (steps : ℕ) (e' pl' h' : List Bool),
          steps ≤ 2 * pl + 3 * e + 1 ∧ e'.length ≤ e ∧ pl'.length ≤ pl ∧ h'.length ≤ pl ∧
          (flip bind (N M c eIn eOut).step)^[steps]
            (some { l := some (.inr .powLoop), var := (M.initialState, none),
                    stk := mk M [] a (List.replicate e true) (List.replicate pl true) [] [] [] (fun _ => []) }) =
            some { l := some (.inr .dInp), var := (M.initialState, none),
                   stk := mk M [] a e' pl' [] [] h' (fun _ => []) }) := by
  intro e; induction e with
  | zero =>
    intro pl
    constructor
    · intro h; subst h
      refine ⟨1, by omega, ?_⟩
      rw [pow_zero, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_zero, List.replicate_succ, List.head?, List.tail, Option.isSome,
        cond_true, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    · intro hne
      cases pl with
      | zero =>
        refine ⟨1, [], [], [], by omega, by simp, by simp, by simp, ?_⟩
        rw [Function.iterate_one]
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.replicate_zero, List.head?, List.tail, Option.isSome, cond_false]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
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
          rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
  | succ e ih =>
    intro pl
    have hstep : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .powLoop), var := (M.initialState, none),
                stk := mk M [] a (List.replicate (e + 1) true) (List.replicate pl true) [] [] [] (fun _ => []) }) =
        some { l := some (.inr .halve), var := (M.initialState, none),
               stk := mk M [] a (List.replicate e true) (List.replicate pl true) [] [] [] (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.replicate_succ, List.head?, List.tail, Option.isSome, cond_true]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    constructor
    · intro h
      have hpl : pl = 2 * 2 ^ e := by rw [h, pow_succ]; ring
      have hh := run_halve_even M c eIn eOut a (List.replicate e true) (2 ^ e) 0
      simp only [List.replicate_zero, Nat.add_zero] at hh
      have hr := run_restP M c eIn eOut a (List.replicate e true) (2 ^ e) 0
      simp only [List.replicate_zero, Nat.add_zero] at hr
      obtain ⟨sRest, hsRest, hrunRest⟩ := (ih (2 ^ e)).1 rfl
      refine ⟨sRest + (2 ^ e + 1) + (2 ^ e + 1) + 1, ?_, ?_⟩
      · omega
      · rw [Function.iterate_add_apply, Function.iterate_one, hstep, hpl,
            Function.iterate_add_apply, hh, Function.iterate_add_apply, hr, hrunRest]
    · intro hne
      rcases Nat.even_or_odd pl with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hpl : pl = 2 * k := by omega
        have hk_ne : k ≠ 2 ^ e := by intro heq; apply hne; rw [hpl, heq, pow_succ]; ring
        have hh := run_halve_even M c eIn eOut a (List.replicate e true) k 0
        simp only [List.replicate_zero, Nat.add_zero] at hh
        have hr := run_restP M c eIn eOut a (List.replicate e true) k 0
        simp only [List.replicate_zero, Nat.add_zero] at hr
        obtain ⟨sRest, e', pl', h', hsRest, he', hpl', hh', hrunRest⟩ := (ih k).2 hk_ne
        refine ⟨sRest + (k + 1) + (k + 1) + 1, e', pl', h', by omega, by omega, by omega, by omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, hstep, hpl,
            Function.iterate_add_apply, hh, Function.iterate_add_apply, hr, hrunRest]
      · have hh := run_halve_odd M c eIn eOut a (List.replicate e true) k 0
        simp only [List.replicate_zero, Nat.add_zero] at hh
        refine ⟨(k + 1) + 1, List.replicate e true, [], List.replicate k true,
          by omega, by simp, by simp, by simp; omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_one, hstep, hk, hh]

private lemma run_mvM (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∀ (a : List Bool) (bs : List (M.Γ M.k₀)),
      (flip bind (N M c eIn eOut).step)^[a.length + 1]
        (some { l := some (.inr .mvM), var := (M.initialState, none),
                stk := mk M [] a [] [] [] [] [] (update (fun _ => []) M.k₀ bs) }) =
        some (lC M c eIn eOut (initList M (a.reverse.map eIn.symm ++ bs))) := by
  intro a; induction a with
  | nil =>
    intro bs; rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
      mk, List.head?, List.tail, Option.isSome, cond_false, lC, initList, Option.map]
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
    have h1 : flip bind (N M c eIn eOut).step
        (some { l := some (.inr .mvM), var := (M.initialState, none),
                stk := mk M [] (b :: as) [] [] [] [] [] (update (fun _ => []) M.k₀ bs) }) =
        some { l := some (.inr .mvM), var := (M.initialState, none),
               stk := mk M [] as [] [] [] [] [] (update (fun _ => []) M.k₀ (eIn.symm b :: bs)) } := by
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

private lemma run_drain (M : FinTM2) (c : ℕ) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (i a e pl pc wl h : List Bool) :
    ∃ steps ≤ i.length + a.length + e.length + pl.length + pc.length + wl.length + h.length + 7,
      (flip bind (N M c eIn eOut).step)^[steps]
        (some { l := some (.inr .dInp), var := (M.initialState, none),
                stk := mk M i a e pl pc wl h (fun _ => []) }) =
        some (haltList (N M c eIn eOut) [eOut.symm false]) := by
  have h1 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dInp), var := (M.initialState, none),
              stk := mk M l a e pl pc wl h (fun _ => []) }) =
      some { l := some (.inr .dAcc), var := (M.initialState, none),
             stk := mk M [] a e pl pc wl h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dInp), var := (M.initialState, none),
                  stk := mk M (b :: bs) a e pl pc wl h (fun _ => []) }) =
          some { l := some (.inr .dInp), var := (M.initialState, none),
                 stk := mk M bs a e pl pc wl h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h2 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dAcc), var := (M.initialState, none),
              stk := mk M [] l e pl pc wl h (fun _ => []) }) =
      some { l := some (.inr .dE), var := (M.initialState, none),
             stk := mk M [] [] e pl pc wl h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dAcc), var := (M.initialState, none),
                  stk := mk M [] (b :: bs) e pl pc wl h (fun _ => []) }) =
          some { l := some (.inr .dAcc), var := (M.initialState, none),
                 stk := mk M [] bs e pl pc wl h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h3 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dE), var := (M.initialState, none),
              stk := mk M [] [] l pl pc wl h (fun _ => []) }) =
      some { l := some (.inr .dP), var := (M.initialState, none),
             stk := mk M [] [] [] pl pc wl h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dE), var := (M.initialState, none),
                  stk := mk M [] [] (b :: bs) pl pc wl h (fun _ => []) }) =
          some { l := some (.inr .dE), var := (M.initialState, none),
                 stk := mk M [] [] bs pl pc wl h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h4 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dP), var := (M.initialState, none),
              stk := mk M [] [] [] l pc wl h (fun _ => []) }) =
      some { l := some (.inr .dPC), var := (M.initialState, none),
             stk := mk M [] [] [] [] pc wl h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dP), var := (M.initialState, none),
                  stk := mk M [] [] [] (b :: bs) pc wl h (fun _ => []) }) =
          some { l := some (.inr .dP), var := (M.initialState, none),
                 stk := mk M [] [] [] bs pc wl h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h5 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dPC), var := (M.initialState, none),
              stk := mk M [] [] [] [] l wl h (fun _ => []) }) =
      some { l := some (.inr .dW), var := (M.initialState, none),
             stk := mk M [] [] [] [] [] wl h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dPC), var := (M.initialState, none),
                  stk := mk M [] [] [] [] (b :: bs) wl h (fun _ => []) }) =
          some { l := some (.inr .dPC), var := (M.initialState, none),
                 stk := mk M [] [] [] [] bs wl h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h6 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dW), var := (M.initialState, none),
              stk := mk M [] [] [] [] [] l h (fun _ => []) }) =
      some { l := some (.inr .dH), var := (M.initialState, none),
             stk := mk M [] [] [] [] [] [] h (fun _ => []) } := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
      rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
    | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dW), var := (M.initialState, none),
                  stk := mk M [] [] [] [] [] (b :: bs) h (fun _ => []) }) =
          some { l := some (.inr .dW), var := (M.initialState, none),
                 stk := mk M [] [] [] [] [] bs h (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  have h7 : ∀ l : List Bool, (flip bind (N M c eIn eOut).step)^[l.length + 1]
      (some { l := some (.inr .dH), var := (M.initialState, none),
              stk := mk M [] [] [] [] [] [] l (fun _ => []) }) =
      some (haltList (N M c eIn eOut) [eOut.symm false]) := by
    intro l; induction l with
    | nil =>
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond_false, haltList]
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
      have hs : flip bind (N M c eIn eOut).step
          (some { l := some (.inr .dH), var := (M.initialState, none),
                  stk := mk M [] [] [] [] [] [] (b :: bs) (fun _ => []) }) =
          some { l := some (.inr .dH), var := (M.initialState, none),
                 stk := mk M [] [] [] [] [] [] bs (fun _ => []) } := by
        dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
          mk, List.head?, List.tail, Option.isSome, cond_true]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
        rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [mk, update]
      rw [hs]; exact ih
  refine ⟨(h.length + 1) + (wl.length + 1) + (pc.length + 1) + (pl.length + 1) +
      (e.length + 1) + (a.length + 1) + (i.length + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, h1 i, Function.iterate_add_apply, h2 a,
      Function.iterate_add_apply, h3 e, Function.iterate_add_apply, h4 pl,
      Function.iterate_add_apply, h5 pc, Function.iterate_add_apply, h6 wl, h7 h]

private lemma eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1.H2 := by
  intro c R ⟨M⟩
  let M' := N M.tm c M.inputAlphabet M.outputAlphabet
  let Ptot : Polynomial ℕ := M.time + Polynomial.C (4 * c + 25) * Polynomial.X + Polynomial.C (4 * c + 30)
  refine ⟨{
    tm := M'
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := Ptot
    outputsFun := fun yw => ?_
  }⟩
  rcases yw with ⟨y, w⟩
  suffices hEx : ∃ s ≤ Ptot.eval (bitEncode (y, w)).length,
      (flip bind M'.step)^[s] (some (initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (y, w))))) =
        some (haltList M' (List.map M.outputAlphabet.invFun [
          match undelimit y with
          | none => false
          | some xs =>
            decide (xs.2 = List.replicate (2 ^ (c * xs.1.length + c)) true) &&
              decide (w.length ≤ xs.2.length) && R (xs.1, w)])) by
    exact Classical.choice (let ⟨s, hle, hs⟩ := hEx; ⟨⟨⟨s, hs⟩, hle⟩⟩)
  set L := (bitEncode (y, w)).length
  have hL_eq : L = 6 * y.length + 3 * w.length + 1 := by
    change (delimit (bitEncode y) ++ bitEncode w).length = _
    rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]; omega
  have hPtot : Ptot.eval L = M.time.eval L + 4 * (c * L) + 25 * L + 4 * c + 30 := by
    simp only [Ptot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hinit : initList M' (List.map (Equiv.refl Bool).invFun (bitEncode (y, w))) =
      { l := some (.inr .px), var := (M.tm.initialState, none),
        stk := mk M.tm (bitEncode (y, w)) [] [] [] [] [] [] (fun _ => []) } := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Equiv.invFun_as_coe, List.map_id, initList, M', N]
    apply congrArg (TM2.Cfg.mk _ _); funext s
    rcases s with (_ | _ | _ | _ | _ | _ | _) | _ <;> rfl
  rw [hinit]
  rcases undelimit_cases y with ⟨x, pad, rfl, h_und⟩ | ⟨h_und, x, hy_eq⟩
  · rw [h_und]
    have hx_le : x.length ≤ L := by
      have : (delimit x ++ pad).length = 2 * x.length + 1 + pad.length := by
        rw [List.length_append, len_delimit]
      omega
    have hpad_le : pad.length ≤ L := by
      have : (delimit x ++ pad).length = 2 * x.length + 1 + pad.length := by
        rw [List.length_append, len_delimit]
      omega
    have hw_le : w.length ≤ L := by omega
    have hcx_le : c * x.length ≤ c * L := Nat.mul_le_mul_left c hx_le
    have hpx := run_px_ok M.tm c M.inputAlphabet M.outputAlphabet x pad w
    by_cases hall : pad = List.replicate pad.length true
    · have hpp := run_ppad_allTrue M.tm c M.inputAlphabet M.outputAlphabet (bitEncode w)
        (delimit (bitEncode x)).reverse (List.replicate (c * x.length + c) true) pad.length 0 0
      simp only [List.replicate_zero, Nat.add_zero] at hpp
      conv at hpp => lhs; rw [← hall]
      have hpw := run_pw M.tm c M.inputAlphabet M.outputAlphabet w (delimit (bitEncode x)).reverse
        (List.replicate (c * x.length + c) true) (List.replicate pad.length true)
        (List.replicate pad.length true) 0
      simp only [List.replicate_zero, Nat.zero_add] at hpw
      have henc_xw : (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse = (bitEncode (x, w)).reverse := by
        change (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse =
          (delimit (bitEncode x) ++ bitEncode w).reverse
        rw [List.reverse_append]
      rw [henc_xw] at hpw
      have hxw_len : (bitEncode (x, w)).length ≤ L := by
        change (delimit (bitEncode x) ++ bitEncode w).length ≤ L
        rw [List.length_append, len_delimit, len_bitEncode_list, len_bitEncode_list]
        have : (delimit x ++ pad).length = 2 * x.length + 1 + pad.length := by
          rw [List.length_append, len_delimit]
        omega
      by_cases hwl : w.length ≤ pad.length
      · have hcmp := run_cmpW_le M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse
          (List.replicate (c * x.length + c) true) (List.replicate pad.length true) w.length pad.length hwl
        have hdpc := run_drainPC M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse
          (List.replicate (c * x.length + c) true) (List.replicate pad.length true) (pad.length - w.length)
        by_cases hpow : pad.length = 2 ^ (c * x.length + c)
        · obtain ⟨sPow, hsPow, hrunPow⟩ :=
            (run_powLoop M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse
              (c * x.length + c) pad.length).1 hpow
          have hmv := run_mvM M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse []
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
          have hupd0 : update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] = fun _ => [] := by
            funext k; by_cases hk : k = M.tm.k₀
            · subst hk; simp [update]
            · simp [update, hk]
          rw [hupd0] at hmv
          obtain ⟨⟨sM, hrunM⟩, hsM⟩ := M.outputsFun (x, w)
          change sM ≤ M.time.eval (bitEncode (x, w)).length at hsM
          have hrunMN := iter_lC M.tm c M.inputAlphabet M.outputAlphabet sM _ _ hrunM
          have hT_le : M.time.eval (bitEncode (x, w)).length ≤ M.time.eval L :=
            eval_mono_nat M.time hxw_len
          refine ⟨sM + ((bitEncode (x, w)).length + 1) + sPow + (pad.length - w.length + 1) +
              (w.length + 1) + (w.length + 1) + (pad.length + 1) + (x.length + 1), ?_, ?_⟩
          · rw [hPtot]; omega
          · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpp,
                Function.iterate_add_apply, hpw, Function.iterate_add_apply, hcmp,
                Function.iterate_add_apply, hdpc, Function.iterate_add_apply, hrunPow,
                Function.iterate_add_apply, hmv]
            erw [hrunMN]
            dsimp only
            have hpad_eq : pad = List.replicate (2 ^ (c * x.length + c)) true := by
              rw [← hpow]; exact hall
            rw [decide_eq_true hpad_eq, decide_eq_true hwl, Bool.true_and, Bool.true_and]
            dsimp only [lC, haltList, M', N]
            apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s
            rcases s with (_ | _ | _ | _ | _ | _ | _) | s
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
        · obtain ⟨sPow, e', pl', h', hsPow, he', hpl', hh', hrunPow⟩ :=
            (run_powLoop M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse
              (c * x.length + c) pad.length).2 hpow
          obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c M.inputAlphabet M.outputAlphabet []
            (bitEncode (x, w)).reverse e' pl' [] [] h'
          refine ⟨sD + sPow + (pad.length - w.length + 1) + (w.length + 1) +
              (w.length + 1) + (pad.length + 1) + (x.length + 1), ?_, ?_⟩
          · rw [hPtot]; simp only [List.length_nil, List.length_reverse] at hsD; omega
          · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpp,
                Function.iterate_add_apply, hpw, Function.iterate_add_apply, hcmp,
                Function.iterate_add_apply, hdpc, Function.iterate_add_apply, hrunPow, hrunD]
            dsimp only
            have hpad_ne : pad ≠ List.replicate (2 ^ (c * x.length + c)) true := by
              intro heq; apply hpow; have := congrArg List.length heq; simpa using this
            rw [decide_eq_false hpad_ne, Bool.false_and, Bool.false_and]
            rfl
      · have hcmp := run_cmpW_gt M.tm c M.inputAlphabet M.outputAlphabet (bitEncode (x, w)).reverse
          (List.replicate (c * x.length + c) true) (List.replicate pad.length true) pad.length w.length (by omega)
        obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c M.inputAlphabet M.outputAlphabet []
          (bitEncode (x, w)).reverse (List.replicate (c * x.length + c) true)
          (List.replicate pad.length true) [] (List.replicate (w.length - pad.length - 1) true) []
        refine ⟨sD + (pad.length + 1) + (w.length + 1) + (pad.length + 1) + (x.length + 1), ?_, ?_⟩
        · rw [hPtot]; simp only [List.length_nil, List.length_replicate, List.length_reverse] at hsD; omega
        · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hpp,
              Function.iterate_add_apply, hpw, Function.iterate_add_apply, hcmp, hrunD]
          dsimp only
          rw [decide_eq_false hwl, Bool.and_false, Bool.false_and]
          rfl
    · obtain ⟨sPad, i', pl', pc', hsPad, hi', hpl', hpc', hrunPad⟩ :=
        run_ppad_hasFalse M.tm c M.inputAlphabet M.outputAlphabet pad (bitEncode w)
          (delimit (bitEncode x)).reverse (List.replicate (c * x.length + c) true) hall
      obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c M.inputAlphabet M.outputAlphabet i'
        (delimit (bitEncode x)).reverse (List.replicate (c * x.length + c) true) pl' pc' [] []
      have hdx_len : (delimit (bitEncode x)).reverse.length ≤ L := by
        rw [List.length_reverse, len_delimit, len_bitEncode_list]
        have : (delimit x ++ pad).length = 2 * x.length + 1 + pad.length := by
          rw [List.length_append, len_delimit]
        omega
      refine ⟨sD + sPad + (x.length + 1), ?_, ?_⟩
      · rw [hPtot]; simp only [List.length_nil, List.length_replicate, len_bitEncode_list] at hsD hi'; omega
      · rw [Function.iterate_add_apply, hpx, Function.iterate_add_apply, hrunPad, hrunD]
        dsimp only
        have hpad_ne : pad ≠ List.replicate (2 ^ (c * x.length + c)) true := by
          intro heq; apply hall; rw [heq]; simp
        rw [decide_eq_false hpad_ne, Bool.false_and, Bool.false_and]
        rfl
  · rw [h_und]
    have hx_le : x.length ≤ L := by
      rcases hy_eq with rfl | rfl
      · rw [len_dPref] at hL_eq; omega
      · rw [List.length_append, len_dPref] at hL_eq; omega
    have hcx_le : c * x.length ≤ c * L := Nat.mul_le_mul_left c hx_le
    have hpx := run_px_none M.tm c M.inputAlphabet M.outputAlphabet y w x hy_eq
    obtain ⟨sD, hsD, hrunD⟩ := run_drain M.tm c M.inputAlphabet M.outputAlphabet (bitEncode w)
      (dPref (bitEncode x)).reverse (List.replicate (c * x.length) true) [] [] [] []
    have hdx_len : (dPref (bitEncode x)).reverse.length = 6 * x.length := by
      rw [List.length_reverse, len_dPref, len_bitEncode_list]; omega
    refine ⟨sD + (x.length + 1), ?_, ?_⟩
    · rw [hPtot]; simp only [List.length_nil, List.length_replicate, len_bitEncode_list, hdx_len] at hsD; omega
    · rw [Function.iterate_add_apply, hpx, hrunD]
      rfl

end OMA.NPnecoNPR2H2R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1.H2 :=
  OMA.NPnecoNPR2H2R1H2.solution

