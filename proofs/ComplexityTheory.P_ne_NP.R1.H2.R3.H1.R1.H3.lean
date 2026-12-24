-- Credit: @GusEllerm (machine), adapted to one call
import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 StateTransition

namespace PneNP_R1_H2_R3_H1_R1_H3

/- ### BitstringEncoding helpers -/

private lemma bitEncode_pair (x r : List Bool) :
    bitEncode (x, r) = delimit (bitEncode x) ++ bitEncode r := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma delimit_append_eq (l rest : List Bool) :
    delimit l ++ rest =
      l.foldr (fun b acc => true :: b :: acc) (false :: rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [delimit, List.cons_append, List.foldr_cons, ih]

private lemma delimit_append_list (l₁ l₂ rest : List Bool) :
    delimit (l₁ ++ l₂) ++ rest =
      l₁.foldr (fun b acc => true :: b :: acc) (delimit l₂ ++ rest) := by
  induction l₁ with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, delimit, List.foldr_cons, ih]

/- ### Lifted 2-call `FinTM2` with 2 auxiliary Bool stacks -/

private abbrev liftΓ (tm : FinTM2) : Fin 2 ⊕ tm.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => tm.Γ k

private def liftStk (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (s0 s1 : List Bool) : ∀ k : Fin 2 ⊕ tm.K, List (liftΓ tm k)
  | Sum.inl 0 => s0
  | Sum.inl 1 => s1
  | Sum.inr k => S k

private lemma update_liftStk_inr (tm : FinTM2) [DecidableEq (Fin 2 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 : List Bool)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (liftStk tm S s0 s1) (Sum.inr k) l =
      liftStk tm (Function.update S k l) s0 s1 := by
  funext x
  cases x with
  | inl j =>
    rw [Function.update_of_ne Sum.inl_ne_inr]
    fin_cases j <;> rfl
  | inr k' =>
    by_cases h : k' = k
    · subst h
      rw [Function.update_self, liftStk, Function.update_self]
    · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h'))]
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private lemma update_liftStk_0 (tm : FinTM2) [DecidableEq (Fin 2 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s0' : List Bool) :
    Function.update (liftStk tm S s0 s1) (Sum.inl 0) s0' =
      liftStk tm S s0' s1 := by
  funext x
  cases x with
  | inl j =>
    by_cases h : j = 0
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h'))]
      fin_cases j <;> simp_all [liftStk]
  | inr k => rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private lemma update_liftStk_1 (tm : FinTM2) [DecidableEq (Fin 2 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s1' : List Bool) :
    Function.update (liftStk tm S s0 s1) (Sum.inl 1) s1' =
      liftStk tm S s0 s1' := by
  funext x
  cases x with
  | inl j =>
    by_cases h : j = 1
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h'))]
      fin_cases j <;> simp_all [liftStk]
  | inr k => rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private def liftStmt (tm : FinTM2) (phase : Bool) :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
      TM2.Stmt (liftΓ tm) (Fin 6 ⊕ Bool × tm.Λ) (tm.σ × Option Bool × Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt tm phase q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt tm phase q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt tm phase q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm phase q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm phase q₁) (liftStmt tm phase q₂)
  | .goto f => .goto (fun v => Sum.inr (phase, f v.1))
  | .halt => .goto (fun _ => if phase then Sum.inl 5 else Sum.inl 2)

private abbrev wrapTM (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool) :
    FinTM2 where
  K := Fin 2 ⊕ tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeSum (Fin 2) tm.K inferInstance tm.kFin
  k₀ := Sum.inr tm.k₀
  k₁ := Sum.inr tm.k₁
  Γ := liftΓ tm
  Λ := Fin 6 ⊕ Bool × tm.Λ
  main := Sum.inl 0
  ΛFin := @instFintypeSum (Fin 6) (Bool × tm.Λ) inferInstance
    (@instFintypeProd Bool tm.Λ inferInstance tm.ΛFin)
  σ := tm.σ × Option Bool × Bool
  initialState := (tm.initialState, none, false)
  σFin := @instFintypeProd tm.σ (Option Bool × Bool) tm.σFin inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m
    | Sum.inl 0 =>
        -- Reverse X from k₀ onto s0; when done, push false :: bitEncode [false] onto k₀
        .pop (Sum.inr tm.k₀) (fun v o => (v.1, o.map e₀, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inl 0) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 0))
          (.push (Sum.inr tm.k₀) (fun _ => e₀.symm false) <|
           .push (Sum.inr tm.k₀) (fun _ => e₀.symm false) <|
           .push (Sum.inr tm.k₀) (fun _ => e₀.symm true) <|
           .push (Sum.inr tm.k₀) (fun _ => e₀.symm false) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 1))
    | Sum.inl 1 =>
        -- Pop s0 onto s1 and delimit-push onto k₀; when done, start Call 1
        .pop (Sum.inl 0) (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr tm.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
           .push (Sum.inr tm.k₀) (fun _ => e₀.symm true) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 1))
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inr (false, tm.main)))
    | Sum.inl _ => .halt
    | Sum.inr (phase, l) => liftStmt tm phase (tm.m l)

private def liftCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (phase : Bool) (s1 : List Bool) (aBit : Bool) (c : tm.Cfg) : (wrapTM tm e₀ e₁).Cfg where
  l := match c.l with
    | none => some (if phase then Sum.inl 5 else Sum.inl 2)
    | some l => some (Sum.inr (phase, l))
  var := (c.var, none, aBit)
  stk := liftStk tm c.stk [] s1

private lemma stepAux_liftStmt (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (phase : Bool) (s1 : List Bool) (aBit : Bool) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) :
    (TM2.stepAux (liftStmt tm phase q) (v, none, aBit) (liftStk tm S [] s1) :
        (wrapTM tm e₀ e₁).Cfg) =
      liftCfg tm e₀ e₁ phase s1 aBit (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    change TM2.stepAux (liftStmt tm phase q) (v, none, aBit)
        (Function.update (liftStk tm S [] s1) (Sum.inr k) (f v :: S k)) = _
    rw [update_liftStk_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    change TM2.stepAux (liftStmt tm phase q) (f v (S k).head?, none, aBit)
        (Function.update (liftStk tm S [] s1) (Sum.inr k) (S k).tail) = _
    rw [update_liftStk_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    change cond (f v) _ _ = liftCfg tm e₀ e₁ phase s1 aBit (cond (f v) _ _)
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma iterate_step_liftCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool)
    (e₁ : tm.Γ tm.k₁ ≃ Bool) (phase : Bool) (s1 : List Bool) (aBit : Bool)
    (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c') :
    (flip bind (wrapTM tm e₀ e₁).step)^[n] (some (liftCfg tm e₀ e₁ phase s1 aBit c)) =
      some (liftCfg tm e₀ e₁ phase s1 aBit c') := by
  induction n generalizing c with
  | zero =>
    have hc : c = c' := Option.some.inj h
    subst hc
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      change (flip bind tm.step)^[n] none = some c' at h
      rw [iterate_none] at h
      cases h
    | some l =>
      change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l) v S)) = some c' at h
      change (flip bind (wrapTM tm e₀ e₁).step)^[n]
        (some (TM2.stepAux (liftStmt tm phase (tm.m l)) (v, none, aBit)
          (liftStk tm S [] s1))) = _
      rw [stepAux_liftStmt]
      exact ih (TM2.stepAux (tm.m l) v S) h

/- ### Helper configuration constructor & single-step `EvalsToInTime` -/

private def mkCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (lbl : Fin 6 ⊕ Bool × tm.Λ) (aBit : Bool)
    (inp s0 s1 : List Bool) : (wrapTM tm e₀ e₁).Cfg where
  l := some lbl
  var := (tm.initialState, none, aBit)
  stk := liftStk tm (initList tm (inp.map e₀.symm)).stk s0 s1

private lemma initList_wrapTM (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (inp : List Bool) :
    initList (wrapTM tm e₀ e₁) (inp.map e₀.symm) =
      mkCfg tm e₀ e₁ (Sum.inl 0) false inp [] [] := by
  unfold initList mkCfg
  congr 1
  funext k
  cases k with
  | inl j =>
    have hne : (Sum.inl j : Fin 2 ⊕ tm.K) ≠ Sum.inr tm.k₀ := Sum.inl_ne_inr
    simp only [dif_neg hne]
    fin_cases j <;> rfl
  | inr k =>
    dsimp only [liftStk, wrapTM]
    by_cases h : k = tm.k₀
    · subst h; simp [initList]
    · have h' : (Sum.inr k : Fin 2 ⊕ tm.K) ≠ Sum.inr tm.k₀ := fun heq => h (Sum.inr.inj heq)
      simp only [dif_neg h', initList, dif_neg h]

private lemma initList_stk_update (tm : FinTM2) (l₁ l₂ : List (tm.Γ tm.k₀)) :
    Function.update (initList tm l₁).stk tm.k₀ l₂ = (initList tm l₂).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

private def evals_step_one {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

/- ### Phase 0: Reverse `X` from `k₀` onto `s0`, then push `false :: bitEncode [false]` -/

private lemma step_rev0_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (inp s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 0) false (b :: inp) s0 []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 0) false inp (b :: s0) []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 0)) (tm.initialState, none, false)
    (liftStk tm (initList tm ((b :: inp).map e₀.symm)).stk s0 [])) = _
  have hk0 : (initList tm ((b :: inp).map e₀.symm)).stk tm.k₀ = e₀.symm b :: inp.map e₀.symm := by
    simp [initList]
  simp only [wrapTM, TM2.stepAux, liftStk, hk0, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, Option.isSome_some, cond_true, Option.getD_some,
    update_liftStk_inr, update_liftStk_0, initList_stk_update]
  rfl

private lemma step_rev0_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 0) false [] s0 []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 1) false (false :: bitEncode [false]) s0 []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 0)) (tm.initialState, none, false)
    (liftStk tm (initList tm []).stk s0 [])) = _
  have hk0 : (initList tm ([] : List (tm.Γ tm.k₀))).stk tm.k₀ = [] := by simp [initList]
  simp only [wrapTM, TM2.stepAux, liftStk, hk0, List.head?_nil, List.tail_nil, Option.map_none,
    Option.isSome_none, cond_false, update_liftStk_inr, Function.update_self, initList_stk_update]
  rfl

private def evals_rev0 (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (inp s0 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 0) false inp s0 [])
      (some (mkCfg tm e₀ e₁ (Sum.inl 1) false (false :: bitEncode [false])
        (inp.reverse ++ s0) []))
      (inp.length + 1) := by
  induction inp generalizing s0 with
  | nil => exact evals_step_one (step_rev0_nil tm e₀ e₁ s0)
  | cons b inp ih =>
    have h1 := evals_step_one (step_rev0_cons tm e₀ e₁ b inp s0)
    have h2 := ih (b :: s0)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    simpa [List.reverse_cons, List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 1: Pop `s0` onto `s1` and delimit-push onto `k₀` -/

private lemma step_p1_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (inp s0 s1 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 1) false inp (b :: s0) s1) =
      some (mkCfg tm e₀ e₁ (Sum.inl 1) false (true :: b :: inp) s0 s1) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 1)) (tm.initialState, none, false)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk (b :: s0) s1)) = _
  have hk0 : (initList tm (inp.map e₀.symm)).stk tm.k₀ = inp.map e₀.symm := by simp [initList]
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_cons, List.tail_cons, Option.isSome_some,
    cond_true, Option.getD_some, update_liftStk_0, update_liftStk_1, update_liftStk_inr, hk0,
    Function.update_self, initList_stk_update]
  rfl

private lemma step_p1_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (inp s1 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 1) false inp [] s1) =
      some (mkCfg tm e₀ e₁ (Sum.inr (false, tm.main)) false inp [] s1) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 1)) (tm.initialState, none, false)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk [] s1)) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    cond_false, update_liftStk_0]
  rfl

private def evals_p1 (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (s0 inp s1 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 1) false inp s0 s1)
      (some (mkCfg tm e₀ e₁ (Sum.inr (false, tm.main)) false
        (s0.reverse.foldr (fun b acc => true :: b :: acc) inp) [] s1))
      (s0.length + 1) := by
  induction s0 generalizing inp s1 with
  | nil => exact evals_step_one (step_p1_nil tm e₀ e₁ inp s1)
  | cons b s0 ih =>
    have h1 := evals_step_one (step_p1_cons tm e₀ e₁ b inp s0 s1)
    have h2 := ih (true :: b :: inp) s1
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have hfold :
        s0.reverse.foldr (fun x acc => true :: x :: acc) (true :: b :: inp) =
          (b :: s0).reverse.foldr (fun x acc => true :: x :: acc) inp := by
      simp [List.foldr_append]
    rw [hfold] at htr
    simpa [List.reverse_cons, List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Final: halt with the output of the call -/

private lemma step_fin (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (L : List (tm.Γ tm.k₁)) :
    (wrapTM tm e₀ e₁).step (liftCfg tm e₀ e₁ false [] false (haltList tm L)) =
      some (haltList (wrapTM tm e₀ e₁) L) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 2)) (tm.initialState, none, false)
    (liftStk tm (haltList tm L).stk [] [])) = _
  simp only [wrapTM, TM2.stepAux]
  congr 1
  unfold haltList
  congr 1
  funext k
  cases k with
  | inl j =>
    have hne : (Sum.inl j : Fin 2 ⊕ tm.K) ≠ Sum.inr tm.k₁ := Sum.inl_ne_inr
    simp only [dif_neg hne]
    fin_cases j <;> rfl
  | inr k =>
    dsimp only [liftStk, wrapTM]
    by_cases h : k = tm.k₁
    · subst h
      simp
    · have h' : (Sum.inr k : Fin 2 ⊕ tm.K) ≠ Sum.inr tm.k₁ := fun heq => h (Sum.inr.inj heq)
      simp only [dif_neg h', dif_neg h]

private lemma eval_nat_poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end PneNP_R1_H2_R3_H1_R1_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1.H3 := by
  intro A ⟨M⟩
  let tm := M.tm
  let e₀ : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let e₁ : tm.Γ tm.k₁ ≃ Bool := M.outputAlphabet
  let W := PneNP_R1_H2_R3_H1_R1_H3.wrapTM tm e₀ e₁
  refine ⟨{
    tm := W
    inputAlphabet := e₀
    outputAlphabet := e₁
    time := M.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun x => ?_ }⟩
  set X := bitEncode x
  set a := A (x, [false])
  change EvalsToInTime W.step
    (initList W (X.map e₀.symm))
    (some (haltList W ((bitEncode a).map e₁.symm)))
    ((M.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval X.length)
  -- Phase 0: reverse X onto s0, push false :: bitEncode [false]
  have h0 := PneNP_R1_H2_R3_H1_R1_H3.evals_rev0 tm e₀ e₁ X []
  simp only [List.append_nil] at h0
  -- Phase 1: delimit-push s0 onto k₀
  have h1 := PneNP_R1_H2_R3_H1_R1_H3.evals_p1 tm e₀ e₁ X.reverse
    (false :: bitEncode [false]) []
  simp only [List.reverse_reverse, List.append_nil,
    ← PneNP_R1_H2_R3_H1_R1_H3.delimit_append_eq] at h1
  -- The call: run tm on (x, [false])
  have hM1 : EvalsToInTime tm.step
      (initList tm ((bitEncode (x, [false])).map e₀.symm))
      (some (haltList tm ((bitEncode a).map e₁.symm)))
      (M.time.eval (bitEncode (x, [false])).length) := M.outputsFun (x, [false])
  have hc1 : EvalsToInTime W.step
      (PneNP_R1_H2_R3_H1_R1_H3.mkCfg tm e₀ e₁ (Sum.inr (false, tm.main)) false
        (delimit X ++ bitEncode [false]) [] [])
      (some (PneNP_R1_H2_R3_H1_R1_H3.liftCfg tm e₀ e₁ false [] false
        (haltList tm ((bitEncode a).map e₁.symm))))
      (M.time.eval (bitEncode (x, [false])).length) := by
    refine ⟨⟨hM1.steps, ?_⟩, hM1.steps_le_m⟩
    have hcfg : PneNP_R1_H2_R3_H1_R1_H3.mkCfg tm e₀ e₁ (Sum.inr (false, tm.main)) false
        (delimit X ++ bitEncode [false]) [] [] =
        PneNP_R1_H2_R3_H1_R1_H3.liftCfg tm e₀ e₁ false [] false
          (initList tm ((bitEncode (x, [false])).map e₀.symm)) := rfl
    rw [hcfg]
    exact PneNP_R1_H2_R3_H1_R1_H3.iterate_step_liftCfg tm e₀ e₁ false [] false
      hM1.steps _ _ hM1.evals_in_steps
  have h5 := PneNP_R1_H2_R3_H1_R1_H3.evals_step_one
    (PneNP_R1_H2_R3_H1_R1_H3.step_fin tm e₀ e₁ ((bitEncode a).map e₁.symm))
  have t1 := EvalsToInTime.trans _ _ _ _ _ _ h0 h1
  have t2 := EvalsToInTime.trans _ _ _ _ _ _ t1 hc1
  have hall := EvalsToInTime.trans _ _ _ _ _ _ t2 h5
  rw [PneNP_R1_H2_R3_H1_R1_H3.initList_wrapTM]
  refine ⟨hall.toEvalsTo, hall.steps_le_m.trans ?_⟩
  have hlen1 : (bitEncode (x, [false])).length ≤ 2 * X.length + 10 := by
    rw [PneNP_R1_H2_R3_H1_R1_H3.bitEncode_pair]
    simp only [List.length_append, length_delimit]
    have hff : (bitEncode ([false] : List Bool)).length = 3 := rfl
    rw [hff]
    dsimp only [X]
    omega
  have hp1 := PneNP_R1_H2_R3_H1_R1_H3.eval_nat_poly_mono M.time hlen1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X, List.length_reverse]
  omega
