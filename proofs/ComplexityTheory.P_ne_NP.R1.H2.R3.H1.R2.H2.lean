import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H2:
--   hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2
-- Credit: @GusEllerm

open ComplexityTheory BitstringEncoding Computability Turing Turing.TM2 StateTransition

namespace PneNP_R1_H2_R3_H1_R2_H2

/- ### BitstringEncoding lemmas for `List Bool`, `List Bool × List Bool`, `Bool` -/

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_pair (x r : List Bool) :
    bitEncode (x, r) = delimit (bitEncode x) ++ bitEncode r := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l ih =>
    simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bitEncode_list_cons, List.length_cons, ih]
    omega

private lemma bitEncode_list_take (x : List Bool) (i : ℕ) :
    (bitEncode x).take (3 * i) = bitEncode (x.take i) := by
  induction x generalizing i with
  | nil => simp [bitEncode_list_nil]
  | cons b x ih =>
    cases i with
    | zero => simp [bitEncode_list_nil]
    | succ i =>
      have h3 : 3 * (i + 1) = 3 * i + 3 := by omega
      rw [h3, bitEncode_list_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
        List.take_succ_cons, bitEncode_list_cons, ih]

private lemma bitEncode_list_drop (x : List Bool) (i : ℕ) :
    (bitEncode x).drop (3 * i) = bitEncode (x.drop i) := by
  induction x generalizing i with
  | nil => simp [bitEncode_list_nil]
  | cons b x ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h3 : 3 * (i + 1) = 3 * i + 3 := by omega
      rw [h3, bitEncode_list_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, ih]

private lemma reverse_drop_eq_take_reverse {α : Type*} (l : List α) (m : ℕ) :
    l.reverse.drop m = (l.take (l.length - m)).reverse := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take]
    congr 1
    simp only [List.length_drop, List.length_reverse] at hj₁
    simp only [List.length_take]
    omega

private lemma reverse_take_reverse_eq_drop {α : Type*} (l : List α) (m : ℕ) :
    (l.reverse.take m).reverse = l.drop (l.length - m) := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj₁ hj₂
    simp only [List.getElem_reverse, List.getElem_take, List.getElem_drop]
    congr 1
    simp only [List.length_reverse, List.length_take] at hj₁
    simp only [List.length_reverse, List.length_take]
    omega

private lemma tail_head?_bitEncode_drop (x : List Bool) (i : ℕ) :
    (bitEncode (x.drop i)).tail.head?.getD false = x[i]?.getD false := by
  cases h : x.drop i with
  | nil =>
    have hle : x.length ≤ i := List.drop_eq_nil_iff.mp h
    rw [List.getElem?_eq_none hle]
    rfl
  | cons b rest =>
    have hlt : i < x.length := by
      by_contra hge
      have := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at h
      cases h
    have hget : x[i] = b := by
      have h0 := congrArg List.head? h
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    rw [List.getElem?_eq_getElem hlt, hget]
    rfl

/- ### Lifted `FinTM2` with 3 auxiliary Bool stacks -/

private abbrev liftΓ (tm : FinTM2) : Fin 3 ⊕ tm.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => tm.Γ k

private def liftStk (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (s0 s1 s2 : List Bool) : ∀ k : Fin 3 ⊕ tm.K, List (liftΓ tm k)
  | Sum.inl 0 => s0
  | Sum.inl 1 => s1
  | Sum.inl 2 => s2
  | Sum.inr k => S k

private lemma update_liftStk_inr (tm : FinTM2) [DecidableEq (Fin 3 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s2 : List Bool)
    (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (liftStk tm S s0 s1 s2) (Sum.inr k) l =
      liftStk tm (Function.update S k l) s0 s1 s2 := by
  funext x
  cases x with
  | inl j =>
    rw [Function.update_of_ne (Sum.inl_ne_inr)]
    fin_cases j <;> rfl
  | inr k' =>
    by_cases h : k' = k
    · subst h
      rw [Function.update_self, liftStk, Function.update_self]
    · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h'))]
      dsimp only [liftStk]
      rw [Function.update_of_ne h]

private lemma update_liftStk_0 (tm : FinTM2) [DecidableEq (Fin 3 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s2 s0' : List Bool) :
    Function.update (liftStk tm S s0 s1 s2) (Sum.inl 0) s0' =
      liftStk tm S s0' s1 s2 := by
  funext x
  cases x with
  | inl j =>
    by_cases h : j = 0
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h'))]
      fin_cases j <;> simp_all [liftStk]
  | inr k => rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private lemma update_liftStk_1 (tm : FinTM2) [DecidableEq (Fin 3 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s2 s1' : List Bool) :
    Function.update (liftStk tm S s0 s1 s2) (Sum.inl 1) s1' =
      liftStk tm S s0 s1' s2 := by
  funext x
  cases x with
  | inl j =>
    by_cases h : j = 1
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h'))]
      fin_cases j <;> simp_all [liftStk]
  | inr k => rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private lemma update_liftStk_2 (tm : FinTM2) [DecidableEq (Fin 3 ⊕ tm.K)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (s0 s1 s2 s2' : List Bool) :
    Function.update (liftStk tm S s0 s1 s2) (Sum.inl 2) s2' =
      liftStk tm S s0 s1 s2' := by
  funext x
  cases x with
  | inl j =>
    by_cases h : j = 2
    · subst h; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h' => h (Sum.inl.inj h'))]
      fin_cases j <;> simp_all [liftStk]
  | inr k => rw [Function.update_of_ne Sum.inr_ne_inl]; rfl

private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
      TM2.Stmt (liftΓ tm) (Fin 7 ⊕ tm.Λ) (tm.σ × Option Bool × Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt tm q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt tm q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt tm q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto f => .goto (fun v => Sum.inr (f v.1))
  | .halt => .goto (fun _ => Sum.inl 6)

private abbrev wrapTM (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool) :
    FinTM2 where
  K := Fin 3 ⊕ tm.K
  kDecidableEq := inferInstance
  kFin := @instFintypeSum (Fin 3) tm.K inferInstance tm.kFin
  k₀ := Sum.inr tm.k₀
  k₁ := Sum.inr tm.k₁
  Γ := liftΓ tm
  Λ := Fin 7 ⊕ tm.Λ
  main := Sum.inl 0
  ΛFin := @instFintypeSum (Fin 7) tm.Λ inferInstance tm.ΛFin
  σ := tm.σ × Option Bool × Bool
  initialState := (tm.initialState, none, false)
  σFin := @instFintypeProd tm.σ (Option Bool × Bool) tm.σFin inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m
    | Sum.inl 0 =>
        -- Undelimit X from k₀ onto s0: X.reverse ends up on s0, R remains on k₀
        .pop (Sum.inr tm.k₀) (fun v o => (v.1, o.map e₀, v.2.2)) <|
        .branch (fun v => v.2.1 == some true)
          (.pop (Sum.inr tm.k₀) (fun v o => (v.1, o.map e₀, v.2.2)) <|
           .push (Sum.inl 0) (fun v => v.2.1.getD false) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 0))
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 1))
    | Sum.inl 1 =>
        -- Lockstep pop R from k₀ onto s1, and pop s0 onto s2 (when s0 nonempty)
        .pop (Sum.inr tm.k₀) (fun v o => (v.1, o.map e₀, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inl 1) (fun v => v.2.1.getD false) <|
           .pop (Sum.inl 0) (fun v o => (v.1, o, v.2.2)) <|
           .branch (fun v => v.2.1.isSome)
             (.push (Sum.inl 2) (fun v => v.2.1.getD false) <|
              .load (fun v => (v.1, none, v.2.2)) <|
              .goto (fun _ => Sum.inl 1))
             (.load (fun v => (v.1, none, v.2.2)) <|
              .goto (fun _ => Sum.inl 1)))
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 2))
    | Sum.inl 2 =>
        -- Read second bit of s2 (= bitEncode (x.drop i)) into targetBit = v.2.2
        .pop (Sum.inl 2) (fun v _ => v) <|
        .pop (Sum.inl 2) (fun v o => (v.1, o, v.2.2)) <|
        .load (fun v => (v.1, none, v.2.1.getD false)) <|
        .goto (fun _ => Sum.inl 3)
    | Sum.inl 3 =>
        -- Drain remaining s2
        .pop (Sum.inl 2) (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 3))
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 4))
    | Sum.inl 4 =>
        -- Restore R from s1 onto k₀, then push delimiter terminator `false`
        .pop (Sum.inl 1) (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr tm.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 4))
          (.push (Sum.inr tm.k₀) (fun _ => e₀.symm false) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 5))
    | Sum.inl 5 =>
        -- Delimit-restore X_pref from s0 onto k₀, then run tm.main
        .pop (Sum.inl 0) (fun v o => (v.1, o, v.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr tm.k₀) (fun v => e₀.symm (v.2.1.getD false)) <|
           .push (Sum.inr tm.k₀) (fun _ => e₀.symm true) <|
           .load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inl 5))
          (.load (fun v => (v.1, none, v.2.2)) <|
           .goto (fun _ => Sum.inr tm.main))
    | Sum.inl 6 =>
        -- Compare tm's output bit on k₁ with saved targetBit, reset state, halt
        .pop (Sum.inr tm.k₁) (fun v o => (v.1, o.map e₁, v.2.2)) <|
        .push (Sum.inr tm.k₁) (fun v => e₁.symm (v.2.1.getD false == v.2.2)) <|
        .load (fun v => (v.1, none, false)) <|
        .halt
    | Sum.inr l => liftStmt tm (tm.m l)

private def liftCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (c : tm.Cfg) : (wrapTM tm e₀ e₁).Cfg where
  l := match c.l with
    | none => some (Sum.inl 6)
    | some l => some (Sum.inr l)
  var := (c.var, none, tb)
  stk := liftStk tm c.stk [] [] []

private lemma stepAux_liftStmt (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) :
    (TM2.stepAux (liftStmt tm q) (v, none, tb) (liftStk tm S [] [] []) :
        (wrapTM tm e₀ e₁).Cfg) =
      liftCfg tm e₀ e₁ tb (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    change TM2.stepAux (liftStmt tm q) (v, none, tb)
        (Function.update (liftStk tm S [] [] []) (Sum.inr k) (f v :: S k)) = _
    rw [update_liftStk_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    change TM2.stepAux (liftStmt tm q) (f v (S k).head?, none, tb)
        (Function.update (liftStk tm S [] [] []) (Sum.inr k) (S k).tail) = _
    rw [update_liftStk_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    change cond (f v) _ _ = liftCfg tm e₀ e₁ tb (cond (f v) _ _)
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma iterate_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma iterate_step_liftCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool)
    (e₁ : tm.Γ tm.k₁ ≃ Bool) (tb : Bool) (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c') :
    (flip bind (wrapTM tm e₀ e₁).step)^[n] (some (liftCfg tm e₀ e₁ tb c)) =
      some (liftCfg tm e₀ e₁ tb c') := by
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
        (some (TM2.stepAux (liftStmt tm (tm.m l)) (v, none, tb)
          (liftStk tm S [] [] []))) = _
      rw [stepAux_liftStmt]
      exact ih (TM2.stepAux (tm.m l) v S) h

private def mkCfg (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (lbl : Fin 7 ⊕ tm.Λ) (tb : Bool) (inp s0 s1 s2 : List Bool) : (wrapTM tm e₀ e₁).Cfg :=
  ⟨some lbl, (tm.initialState, none, tb),
    liftStk tm (initList tm (inp.map e₀.symm)).stk s0 s1 s2⟩

private lemma initList_wrapTM (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (s : List Bool) :
    initList (wrapTM tm e₀ e₁) (s.map e₀.symm) =
      mkCfg tm e₀ e₁ (Sum.inl 0) false s [] [] [] := by
  unfold initList mkCfg
  congr 1
  funext k
  cases k with
  | inl j =>
    have hne : (Sum.inl j : Fin 3 ⊕ tm.K) ≠ Sum.inr tm.k₀ := Sum.inl_ne_inr
    simp only [wrapTM, dif_neg hne]
    fin_cases j <;> rfl
  | inr k =>
    dsimp only [liftStk, wrapTM]
    by_cases h : k = tm.k₀
    · subst h; simp [initList]
    · have h' : (Sum.inr k : Fin 3 ⊕ tm.K) ≠ Sum.inr tm.k₀ := fun heq => h (Sum.inr.inj heq)
      simp only [dif_neg h', initList, dif_neg h]

private lemma initList_stk_update (tm : FinTM2) (s₁ s₂ : List (tm.Γ tm.k₀)) :
    Function.update (initList tm s₁).stk tm.k₀ s₂ = (initList tm s₂).stk := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    rw [Function.update_self]
    simp [initList]
  · rw [Function.update_of_ne h]
    simp [initList, h]

private lemma initList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

private def evals_step_one {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by change f a = some b; exact h⟩, le_rfl⟩

/- ### Phase 0: Undelimit `X` from `k₀` onto `s0` -/

private lemma step_undel_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (rest s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 0) false (false :: rest) s0 [] []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 1) false rest s0 [] []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 0)) (tm.initialState, none, false)
    (liftStk tm (initList tm ((false :: rest).map e₀.symm)).stk s0 [] [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, initList_stk_self, List.map_cons, List.head?_cons,
    List.tail_cons, Option.map_some, Equiv.apply_symm_apply]
  have hcond : (some false == some true) = false := rfl
  rw [hcond, cond_false]
  simp only [update_liftStk_inr, initList_stk_update]
  rfl

private lemma step_undel_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (rest s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 0) false (true :: b :: rest) s0 [] []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 0) false rest (b :: s0) [] []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 0)) (tm.initialState, none, false)
    (liftStk tm (initList tm ((true :: b :: rest).map e₀.symm)).stk s0 [] [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, initList_stk_self, List.map_cons, List.head?_cons,
    List.tail_cons, Option.map_some, Equiv.apply_symm_apply]
  have hcond : (some true == some true) = true := rfl
  rw [hcond, cond_true]
  simp only [update_liftStk_inr, initList_stk_update, liftStk, initList_stk_self,
    List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
    Option.getD_some, update_liftStk_0]
  rfl

private def evals_undel (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (l rest s0 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 0) false (delimit l ++ rest) s0 [] [])
      (some (mkCfg tm e₀ e₁ (Sum.inl 1) false rest (l.reverse ++ s0) [] []))
      (l.length + 1) := by
  induction l generalizing s0 with
  | nil => exact evals_step_one (step_undel_nil tm e₀ e₁ rest s0)
  | cons b l ih =>
    have h1 := evals_step_one (step_undel_cons tm e₀ e₁ b (delimit l ++ rest) s0)
    have h2 := ih (b :: s0)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have hrev : l.reverse ++ b :: s0 = (b :: l).reverse ++ s0 := by simp [List.append_assoc]
    rw [hrev] at htr
    simpa [delimit, List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 1: Lockstep pop `R` from `k₀` onto `s1` and `s0` onto `s2` -/

private lemma step_lock_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (s0 s1 s2 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 1) false [] s0 s1 s2) =
      some (mkCfg tm e₀ e₁ (Sum.inl 2) false [] s0 s1 s2) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 1)) (tm.initialState, none, false)
    (liftStk tm (initList tm ([].map e₀.symm)).stk s0 s1 s2)) = _
  simp only [wrapTM, TM2.stepAux, liftStk, initList_stk_self, List.map_nil, List.head?_nil,
    List.tail_nil, Option.map_none, Option.isSome_none, cond_false, update_liftStk_inr,
    initList_stk_update]
  rfl

private lemma step_lock_cons_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (c b : Bool) (rest s0 s1 s2 : List Bool) :
    (wrapTM tm e₀ e₁).step
        (mkCfg tm e₀ e₁ (Sum.inl 1) false (c :: rest) (b :: s0) s1 s2) =
      some (mkCfg tm e₀ e₁ (Sum.inl 1) false rest s0 (c :: s1) (b :: s2)) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 1)) (tm.initialState, none, false)
    (liftStk tm (initList tm ((c :: rest).map e₀.symm)).stk (b :: s0) s1 s2)) = _
  simp only [wrapTM, TM2.stepAux, liftStk, initList_stk_self, List.map_cons, List.head?_cons,
    List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some, cond_true,
    Option.getD_some, update_liftStk_inr, initList_stk_update, update_liftStk_1,
    update_liftStk_0, update_liftStk_2]
  rfl

private lemma step_lock_cons_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (c : Bool) (rest s1 s2 : List Bool) :
    (wrapTM tm e₀ e₁).step
        (mkCfg tm e₀ e₁ (Sum.inl 1) false (c :: rest) [] s1 s2) =
      some (mkCfg tm e₀ e₁ (Sum.inl 1) false rest [] (c :: s1) s2) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 1)) (tm.initialState, none, false)
    (liftStk tm (initList tm ((c :: rest).map e₀.symm)).stk [] s1 s2)) = _
  simp only [wrapTM, TM2.stepAux, liftStk, initList_stk_self, List.map_cons, List.head?_cons,
    List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some, cond_true,
    Option.getD_some, update_liftStk_inr, initList_stk_update, update_liftStk_1,
    List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, update_liftStk_0]
  rfl

private def evals_lock (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (R s0 s1 s2 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 1) false R s0 s1 s2)
      (some (mkCfg tm e₀ e₁ (Sum.inl 2) false []
        (s0.drop R.length) (R.reverse ++ s1) ((s0.take R.length).reverse ++ s2)))
      (R.length + 1) := by
  induction R generalizing s0 s1 s2 with
  | nil =>
    simpa using evals_step_one (step_lock_nil tm e₀ e₁ s0 s1 s2)
  | cons c R ih =>
    cases s0 with
    | nil =>
      have h1 := evals_step_one (step_lock_cons_nil tm e₀ e₁ c R s1 s2)
      have h2 := ih [] (c :: s1) s2
      have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      have hrev : R.reverse ++ c :: s1 = (c :: R).reverse ++ s1 := by simp [List.append_assoc]
      rw [hrev] at htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using htr
    | cons b s0 =>
      have h1 := evals_step_one (step_lock_cons_cons tm e₀ e₁ c b R s0 s1 s2)
      have h2 := ih s0 (c :: s1) (b :: s2)
      have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      have hrev1 : R.reverse ++ c :: s1 = (c :: R).reverse ++ s1 := by simp [List.append_assoc]
      have hrev2 : (s0.take R.length).reverse ++ b :: s2 =
          ((b :: s0).take (R.length + 1)).reverse ++ s2 := by
        simp [List.append_assoc]
      rw [hrev1, hrev2] at htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 2: Extract second bit of `s2` into `targetBit` -/

private lemma step_extract (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (s0 s1 s2 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 2) false [] s0 s1 s2) =
      some (mkCfg tm e₀ e₁ (Sum.inl 3) (s2.tail.head?.getD false) [] s0 s1 s2.tail.tail) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 2)) (tm.initialState, none, false)
    (liftStk tm (initList tm ([].map e₀.symm)).stk s0 s1 s2)) = _
  simp only [wrapTM, TM2.stepAux, liftStk, update_liftStk_2]
  rfl

/- ### Phase 3: Drain remaining `s2` -/

private lemma step_drain_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (s0 s1 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 3) tb [] s0 s1 []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 4) tb [] s0 s1 []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 3)) (tm.initialState, none, tb)
    (liftStk tm (initList tm ([].map e₀.symm)).stk s0 s1 [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    cond_false, update_liftStk_2]
  rfl

private lemma step_drain_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb b : Bool) (s0 s1 s2 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 3) tb [] s0 s1 (b :: s2)) =
      some (mkCfg tm e₀ e₁ (Sum.inl 3) tb [] s0 s1 s2) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 3)) (tm.initialState, none, tb)
    (liftStk tm (initList tm ([].map e₀.symm)).stk s0 s1 (b :: s2))) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_cons, List.tail_cons, Option.isSome_some,
    cond_true, update_liftStk_2]
  rfl

private def evals_drain (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (s0 s1 s2 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 3) tb [] s0 s1 s2)
      (some (mkCfg tm e₀ e₁ (Sum.inl 4) tb [] s0 s1 []))
      (s2.length + 1) := by
  induction s2 with
  | nil => exact evals_step_one (step_drain_nil tm e₀ e₁ tb s0 s1)
  | cons b s2 ih =>
    have h1 := evals_step_one (step_drain_cons tm e₀ e₁ tb b s0 s1 s2)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 ih
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 4: Restore `R` from `s1` onto `k₀` and push `false` -/

private lemma step_restR_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (inp s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 4) tb inp s0 [] []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 5) tb (false :: inp) s0 [] []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 4)) (tm.initialState, none, tb)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk s0 [] [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    cond_false, update_liftStk_1, initList_stk_self, update_liftStk_inr, initList_stk_update]
  rfl

private lemma step_restR_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb c : Bool) (inp s0 s1 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 4) tb inp s0 (c :: s1) []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 4) tb (c :: inp) s0 s1 []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 4)) (tm.initialState, none, tb)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk s0 (c :: s1) [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_cons, List.tail_cons, Option.isSome_some,
    cond_true, Option.getD_some, update_liftStk_1, initList_stk_self, update_liftStk_inr,
    initList_stk_update]
  rfl

private def evals_restR (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (s1 inp s0 : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 4) tb inp s0 s1 [])
      (some (mkCfg tm e₀ e₁ (Sum.inl 5) tb (false :: (s1.reverse ++ inp)) s0 [] []))
      (s1.length + 1) := by
  induction s1 generalizing inp with
  | nil => exact evals_step_one (step_restR_nil tm e₀ e₁ tb inp s0)
  | cons c s1 ih =>
    have h1 := evals_step_one (step_restR_cons tm e₀ e₁ tb c inp s0 s1)
    have h2 := ih (c :: inp)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have hrev : s1.reverse ++ c :: inp = (c :: s1).reverse ++ inp := by simp [List.append_assoc]
    rw [hrev] at htr
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 5: Delimit-restore `X_pref` from `s0` onto `k₀`, then jump to `tm.main` -/

private lemma step_delim_nil (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (inp : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 5) tb inp [] [] []) =
      some (mkCfg tm e₀ e₁ (Sum.inr tm.main) tb inp [] [] []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 5)) (tm.initialState, none, tb)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk [] [] [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_nil, List.tail_nil, Option.isSome_none,
    cond_false, update_liftStk_0]
  rfl

private lemma step_delim_cons (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb b : Bool) (inp s0 : List Bool) :
    (wrapTM tm e₀ e₁).step (mkCfg tm e₀ e₁ (Sum.inl 5) tb inp (b :: s0) [] []) =
      some (mkCfg tm e₀ e₁ (Sum.inl 5) tb (true :: b :: inp) s0 [] []) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 5)) (tm.initialState, none, tb)
    (liftStk tm (initList tm (inp.map e₀.symm)).stk (b :: s0) [] [])) = _
  simp only [wrapTM, TM2.stepAux, liftStk, List.head?_cons, List.tail_cons, Option.isSome_some,
    cond_true, Option.getD_some, update_liftStk_0, initList_stk_self, update_liftStk_inr,
    initList_stk_update]
  rfl

private lemma delimit_append_eq (l rest : List Bool) :
    delimit l ++ rest =
      l.foldr (fun b acc => true :: b :: acc) (false :: rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [delimit, List.cons_append, List.foldr_cons, ih]

private def evals_delim (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (tb : Bool) (s0 inp : List Bool) :
    EvalsToInTime (wrapTM tm e₀ e₁).step
      (mkCfg tm e₀ e₁ (Sum.inl 5) tb inp s0 [] [])
      (some (mkCfg tm e₀ e₁ (Sum.inr tm.main) tb
        (s0.reverse.foldr (fun b acc => true :: b :: acc) inp) [] [] []))
      (s0.length + 1) := by
  induction s0 generalizing inp with
  | nil => exact evals_step_one (step_delim_nil tm e₀ e₁ tb inp)
  | cons b s0 ih =>
    have h1 := evals_step_one (step_delim_cons tm e₀ e₁ tb b inp s0)
    have h2 := ih (true :: b :: inp)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    have hfold :
        s0.reverse.foldr (fun x acc => true :: x :: acc) (true :: b :: inp) =
          (b :: s0).reverse.foldr (fun x acc => true :: x :: acc) inp := by
      simp [List.foldr_append]
    rw [hfold] at htr
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using htr

/- ### Phase 6: Compare `tm` output with `targetBit` and halt -/

private lemma step_post (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool)
    (a tb : Bool) :
    (wrapTM tm e₀ e₁).step
        (liftCfg tm e₀ e₁ tb (haltList tm ([a].map e₁.symm))) =
      some (haltList (wrapTM tm e₀ e₁) ([a == tb].map e₁.symm)) := by
  change some (TM2.stepAux ((wrapTM tm e₀ e₁).m (Sum.inl 6)) (tm.initialState, none, tb)
    (liftStk tm (haltList tm [e₁.symm a]).stk [] [] [])) = _
  have hk1 : (haltList tm [e₁.symm a]).stk tm.k₁ = [e₁.symm a] := by simp [haltList]
  simp only [wrapTM, TM2.stepAux, liftStk, hk1, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, Option.getD_some, update_liftStk_inr]
  congr 1
  unfold haltList
  congr 1
  funext k
  cases k with
  | inl j =>
    have hne : (Sum.inl j : Fin 3 ⊕ tm.K) ≠ Sum.inr tm.k₁ := Sum.inl_ne_inr
    simp only [dif_neg hne]
    fin_cases j <;> rfl
  | inr k =>
    dsimp only [liftStk, wrapTM]
    by_cases h : k = tm.k₁
    · subst h
      simp [Function.update_self]
    · have h' : (Sum.inr k : Fin 3 ⊕ tm.K) ≠ Sum.inr tm.k₁ := fun heq => h (Sum.inr.inj heq)
      simp only [dif_neg h', Function.update_of_ne h, dif_neg h]

private lemma eval_nat_poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end PneNP_R1_H2_R3_H1_R2_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2.H2 := by
  intro A ⟨M⟩
  let tm := M.tm
  let e₀ : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let e₁ : tm.Γ tm.k₁ ≃ Bool := M.outputAlphabet
  let W := PneNP_R1_H2_R3_H1_R2_H2.wrapTM tm e₀ e₁
  refine ⟨{
    tm := W
    inputAlphabet := e₀
    outputAlphabet := e₁
    time := M.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 7
    outputsFun := fun ⟨x, r⟩ => ?_ }⟩
  set i := x.length - r.length
  set X := bitEncode x
  set R := bitEncode r
  set tb := x[i]?.getD false
  set out := A (x.take i, r)
  change EvalsToInTime W.step
    (initList W ((bitEncode (x, r)).map e₀.symm))
    (some (haltList W ((bitEncode (out == tb)).map e₁.symm)))
    ((M.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 7).eval (bitEncode (x, r)).length)
  -- Key bitstring identities
  have hlenX : X.length = 3 * x.length := PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length x
  have hlenR : R.length = 3 * r.length := PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length r
  have hdiff : X.length - R.length = 3 * i := by omega
  have hs0_eq : X.reverse.drop R.length = (bitEncode (x.take i)).reverse := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.reverse_drop_eq_take_reverse, hdiff,
      PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_take]
  have hs2_eq : (X.reverse.take R.length).reverse = bitEncode (x.drop i) := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.reverse_take_reverse_eq_drop, hdiff,
      PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_drop]
  have htb : (bitEncode (x.drop i)).tail.head?.getD false = tb :=
    PneNP_R1_H2_R3_H1_R2_H2.tail_head?_bitEncode_drop x i
  -- Phase 0: undelimit X
  have h0 := PneNP_R1_H2_R3_H1_R2_H2.evals_undel tm e₀ e₁ X R []
  simp only [List.append_nil] at h0
  -- Phase 1: lockstep pop R and X.reverse
  have h1 := PneNP_R1_H2_R3_H1_R2_H2.evals_lock tm e₀ e₁ R X.reverse [] []
  simp only [List.append_nil, hs0_eq, hs2_eq] at h1
  -- Phase 2: extract target bit
  have h2 := PneNP_R1_H2_R3_H1_R2_H2.evals_step_one
    (PneNP_R1_H2_R3_H1_R2_H2.step_extract tm e₀ e₁
      (bitEncode (x.take i)).reverse R.reverse (bitEncode (x.drop i)))
  rw [htb] at h2
  -- Phase 3: drain remainder of s2
  have h3 := PneNP_R1_H2_R3_H1_R2_H2.evals_drain tm e₀ e₁ tb
    (bitEncode (x.take i)).reverse R.reverse (bitEncode (x.drop i)).tail.tail
  -- Phase 4: restore R and push false
  have h4 := PneNP_R1_H2_R3_H1_R2_H2.evals_restR tm e₀ e₁ tb
    R.reverse [] (bitEncode (x.take i)).reverse
  simp only [List.reverse_reverse, List.append_nil] at h4
  -- Phase 5: delimit-restore bitEncode (x.take i)
  have h5 := PneNP_R1_H2_R3_H1_R2_H2.evals_delim tm e₀ e₁ tb
    (bitEncode (x.take i)).reverse (false :: R)
  simp only [List.reverse_reverse, ← PneNP_R1_H2_R3_H1_R2_H2.delimit_append_eq] at h5
  -- Phase 6a: run lifted tm on bitEncode (x.take i, r)
  have hM : EvalsToInTime tm.step
      (initList tm ((bitEncode (x.take i, r)).map e₀.symm))
      (some (haltList tm ((bitEncode out).map e₁.symm)))
      (M.time.eval (bitEncode (x.take i, r)).length) := M.outputsFun (x.take i, r)
  have h6a : EvalsToInTime W.step
      (PneNP_R1_H2_R3_H1_R2_H2.mkCfg tm e₀ e₁ (Sum.inr tm.main) tb
        (delimit (bitEncode (x.take i)) ++ R) [] [] [])
      (some (PneNP_R1_H2_R3_H1_R2_H2.liftCfg tm e₀ e₁ tb
        (haltList tm ([out].map e₁.symm))))
      (M.time.eval (bitEncode (x.take i, r)).length) := by
    refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
    have hcfg : PneNP_R1_H2_R3_H1_R2_H2.mkCfg tm e₀ e₁ (Sum.inr tm.main) tb
        (delimit (bitEncode (x.take i)) ++ R) [] [] [] =
        PneNP_R1_H2_R3_H1_R2_H2.liftCfg tm e₀ e₁ tb
          (initList tm ((bitEncode (x.take i, r)).map e₀.symm)) := rfl
    rw [hcfg]
    exact PneNP_R1_H2_R3_H1_R2_H2.iterate_step_liftCfg tm e₀ e₁ tb hM.steps _ _ hM.evals_in_steps
  -- Phase 6b: compare output with targetBit and halt
  have h6b := PneNP_R1_H2_R3_H1_R2_H2.evals_step_one
    (PneNP_R1_H2_R3_H1_R2_H2.step_post tm e₀ e₁ out tb)
  -- Chain all phases
  have h01 := EvalsToInTime.trans _ _ _ _ _ _ h0 h1
  have h02 := EvalsToInTime.trans _ _ _ _ _ _ h01 h2
  have h03 := EvalsToInTime.trans _ _ _ _ _ _ h02 h3
  have h04 := EvalsToInTime.trans _ _ _ _ _ _ h03 h4
  have h05 := EvalsToInTime.trans _ _ _ _ _ _ h04 h5
  have h06a := EvalsToInTime.trans _ _ _ _ _ _ h05 h6a
  have hall := EvalsToInTime.trans _ _ _ _ _ _ h06a h6b
  have hinit : initList W ((bitEncode (x, r)).map e₀.symm) =
      PneNP_R1_H2_R3_H1_R2_H2.mkCfg tm e₀ e₁ (Sum.inl 0) false (delimit X ++ R) [] [] [] := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.initList_wrapTM, PneNP_R1_H2_R3_H1_R2_H2.bitEncode_pair]
  rw [hinit]
  refine ⟨hall.toEvalsTo, hall.steps_le_m.trans ?_⟩
  -- Time bound arithmetic
  have htake_len : (bitEncode (x.take i)).length ≤ (bitEncode x).length := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length,
      PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length]
    have := List.length_take_le i x
    omega
  have hdrop_len : (bitEncode (x.drop i)).tail.tail.length ≤ (bitEncode x).length := by
    have h1' : (bitEncode (x.drop i)).tail.tail.length ≤ (bitEncode (x.drop i)).length := by
      simp [List.length_tail]; omega
    rw [PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length] at h1'
    rw [PneNP_R1_H2_R3_H1_R2_H2.bitEncode_list_length]
    have h2' : (x.drop i).length ≤ x.length := by simp
    omega
  have hinp_le : (bitEncode (x.take i, r)).length ≤ (bitEncode (x, r)).length := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.bitEncode_pair, PneNP_R1_H2_R3_H1_R2_H2.bitEncode_pair]
    simp only [List.length_append, length_delimit]
    omega
  have hpoly : M.time.eval (bitEncode (x.take i, r)).length ≤
      M.time.eval (bitEncode (x, r)).length :=
    PneNP_R1_H2_R3_H1_R2_H2.eval_nat_poly_mono M.time hinp_le
  have htot_len : (bitEncode (x, r)).length = 2 * (bitEncode x).length + 1 + (bitEncode r).length := by
    rw [PneNP_R1_H2_R3_H1_R2_H2.bitEncode_pair]
    simp only [List.length_append, length_delimit]
  dsimp only [X, R] at *
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_reverse]
  omega
