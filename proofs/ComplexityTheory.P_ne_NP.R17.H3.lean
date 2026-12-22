import OMAReductions.R_ComplexityTheory_P_ne_NP_R17

-- Step ComplexityTheory.P_ne_NP.R17.H3: if D is in P, then (if D x = b then a else x) is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function
open Polynomial hiding update

namespace OMA.PneNPR17H3

private inductive Aux | inp | dup | sav deriving DecidableEq

private instance : Fintype Aux := ⟨{.inp, .dup, .sav}, by rintro (_ | _ | _) <;> simp⟩

private inductive Ph | cp | mv | drainA | copyX deriving DecidableEq

private instance : Fintype Ph :=
  ⟨{.cp, .mv, .drainA, .copyX}, by rintro (_ | _ | _ | _) <;> simp⟩

private abbrev G (M : FinTM2) : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn k (fun _ => Bool) M.Γ

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | c :: cs, q => TM2.Stmt.push k (fun _ => c) (pushList k cs q)

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (cs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k cs q) v S =
      TM2.stepAux q v (update S k (cs.reverse ++ S k)) := by
  induction cs generalizing S with
  | nil => simp [pushList]
  | cons c cs ih =>
    simp only [pushList, TM2.stepAux, ih, update_idem, update_self, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private def lS (M : FinTM2) (eOut : M.Γ M.k₁ ≃ Bool) (b : Bool) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS M eOut b q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS M eOut b q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS M eOut b q)
  | .load f q => .load (fun v => (f v.1, v.2)) (lS M eOut b q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS M eOut b q₁) (lS M eOut b q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt =>
    .pop (.inr M.k₁) (fun v o => (v.1, o.map eOut)) <|
      .branch (fun v => v.2 == some b)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .drainA)
        (.load (fun v => (v.1, none)) <| .goto fun _ => .inr .copyX)

private def prg (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) :
    M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M eOut b (M.m l)
  | .inr .cp =>
    .pop (.inl .inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inl .dup) (fun v => v.2.getD false) <|
         .push (.inl .sav) (fun v => v.2.getD false) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .cp)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
  | .inr .mv =>
    .pop (.inl .dup) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => eIn.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .mv)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inl M.main)
  | .inr .drainA =>
    .pop (.inl .sav) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .drainA)
        (.load (fun v => (v.1, none)) <|
         pushList (.inr M.k₁) as.reverse .halt)
  | .inr .copyX =>
    .pop (.inl .sav) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₁) (fun v => eOut.symm (v.2.getD false)) <|
         .load (fun v => (v.1, none)) <|
         .goto fun _ => .inr .copyX)
        (.load (fun v => (v.1, none)) <| .halt)

private def N (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := .inl .inp
    k₁ := .inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := .inr .cp
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg M eIn eOut b as }

private def mk (M : FinTM2) (i d s : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | .inl .inp => i
  | .inl .dup => d
  | .inl .sav => s
  | .inr k => S k

@[simp] private lemma ur (M : FinTM2) (i d s : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (v : List (M.Γ k)) :
    update (mk M i d s S) (.inr k) v = mk M i d s (update S k v) := by
  funext j; rcases j with (_ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private def lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (sav : List Bool) (c : M.Cfg) :
    (N M eIn eOut b as).Cfg :=
  match c.l with
  | some l => { l := some (.inl l), var := (c.var, none), stk := mk M [] [] sav c.stk }
  | none =>
    match c.stk M.k₁ with
    | [] =>
      { l := some (.inr .copyX), var := (c.var, none),
        stk := mk M [] [] sav (update c.stk M.k₁ []) }
    | x :: rest =>
      { l := some (.inr (if eOut x = b then .drainA else .copyX)),
        var := (c.var, none),
        stk := mk M [] [] sav (update c.stk M.k₁ rest) }

private lemma stepAux_lS (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (sav : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lS M eOut b q) (v, none) (mk M [] [] sav S) =
      lC M eIn eOut b as sav (TM2.stepAux q v S) := by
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
  | goto f =>
    simp [lS, TM2.stepAux, lC]; rfl
  | halt =>
    simp only [lS, TM2.stepAux, lC, mk]
    cases h : S M.k₁ with
    | nil =>
      simp [ur]; rfl
    | cons x rest =>
      cases hex : eOut x <;> cases b <;> (simp [hex, ur]; try rfl)

private lemma iter_lC (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (sav : List Bool) (n : ℕ) (c : M.Cfg) :
    ∀ c', (flip bind M.step)^[n] (some c) = some c' →
    (∀ k < n, ∃ ck, (flip bind M.step)^[k] (some c) = some ck ∧ ck.l.isSome) →
    (flip bind (N M eIn eOut b as).step)^[n] (some (lC M eIn eOut b as sav c)) =
      some (lC M eIn eOut b as sav c') := by
  induction n generalizing c with
  | zero =>
    intro c' hc' _
    injection hc' with h; subst h; rfl
  | succ n ih =>
    intro c' hc' hall
    obtain ⟨c0, hc0, hl0⟩ := hall 0 (Nat.zero_lt_succ n)
    injection hc0 with h0; subst h0
    rcases c with ⟨_ | l, var, stk⟩
    · simp at hl0
    · rw [Function.iterate_succ_apply] at hc' ⊢
      have hstM : flip bind M.step (some { l := some l, var := var, stk := stk }) =
          some (TM2.stepAux (M.m l) var stk) := rfl
      have hstN : flip bind (N M eIn eOut b as).step
          (some (lC M eIn eOut b as sav { l := some l, var := var, stk := stk })) =
          some (lC M eIn eOut b as sav (TM2.stepAux (M.m l) var stk)) := by
        change some (TM2.stepAux (lS M eOut b (M.m l)) (var, none) (mk M [] [] sav stk)) = _
        exact congrArg some (stepAux_lS M eIn eOut b as sav (M.m l) var stk)
      rw [hstM] at hc'
      rw [hstN]
      refine ih (TM2.stepAux (M.m l) var stk) c' hc' (fun k hk => ?_)
      have h' := hall (k + 1) (Nat.succ_lt_succ hk)
      rw [Function.iterate_succ_apply, hstM] at h'
      exact h'

private lemma min_steps_active (M : FinTM2) (c c' : M.Cfg) (hc' : c'.l = none) :
    ∀ n, (flip bind M.step)^[n] (some c) = some c' →
    ∃ m ≤ n, (flip bind M.step)^[m] (some c) = some c' ∧
      ∀ k < m, ∃ ck, (flip bind M.step)^[k] (some c) = some ck ∧ ck.l.isSome := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hall : ∀ k < n, ∃ ck, (flip bind M.step)^[k] (some c) = some ck ∧ ck.l.isSome
    · exact ⟨n, le_rfl, hn, hall⟩
    · push_neg at hall
      obtain ⟨k, hkn, hk⟩ := hall
      cases hck : (flip bind M.step)^[k] (some c) with
      | none =>
        have hnone : (flip bind M.step)^[n] (some c) = none := by
          rw [show n = (n - k) + k by omega, Function.iterate_add_apply, hck]
          clear * -; induction (n - k) with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone] at hn; cases hn
      | some ck =>
        have hln : ck.l = none := by
          have := hk ck hck
          cases hcl : ck.l with
          | none => rfl
          | some _ => simp [hcl] at this
        have hnone : (flip bind M.step)^[n] (some c) = none := by
          rw [show n = (n - k - 1) + 1 + k by omega, Function.iterate_add_apply, hck,
            Function.iterate_add_apply]
          have h1 : flip bind M.step (some ck) = none := by
            rcases ck with ⟨l, v, s⟩; simp only at hln; subst hln; rfl
          rw [Function.iterate_one, h1]
          clear * -; induction (n - k - 1) with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone] at hn; cases hn

private lemma run_cp (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (i d s : List Bool) :
    (flip bind (N M eIn eOut b as).step)^[i.length + 1]
      (some { l := some (.inr .cp), var := (M.initialState, none),
              stk := mk M i d s (fun _ => []) }) =
      some { l := some (.inr .mv), var := (M.initialState, none),
             stk := mk M [] (i.reverse ++ d) (i.reverse ++ s) (fun _ => []) } := by
  induction i generalizing d s with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut b as).step
        (some { l := some (.inr .cp), var := (M.initialState, none),
                stk := mk M (c :: cs) d s (fun _ => []) }) =
        some { l := some (.inr .cp), var := (M.initialState, none),
               stk := mk M cs (c :: d) (c :: s) (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _) | _ <;> simp [mk, update]
    rw [h1, ih]
    simp

private lemma run_mv (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (d s : List Bool) (t : List (M.Γ M.k₀)) :
    (flip bind (N M eIn eOut b as).step)^[d.length + 1]
      (some { l := some (.inr .mv), var := (M.initialState, none),
              stk := mk M [] d s (update (fun _ => []) M.k₀ t) }) =
      some { l := some (.inl M.main), var := (M.initialState, none),
             stk := mk M [] [] s (update (fun _ => []) M.k₀ (d.reverse.map eIn.symm ++ t)) } := by
  induction d generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, List.reverse_nil,
      List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _) | _ <;> simp [mk, update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut b as).step
        (some { l := some (.inr .mv), var := (M.initialState, none),
                stk := mk M [] (c :: cs) s (update (fun _ => []) M.k₀ t) }) =
        some { l := some (.inr .mv), var := (M.initialState, none),
               stk := mk M [] cs s (update (fun _ => []) M.k₀ (eIn.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _) | j
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hj : j = M.k₀
        · subst hj; simp [mk, update]
        · simp [mk, update, hj]
    rw [h1, ih]
    simp

private lemma run_drainA (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (s : List Bool) :
    (flip bind (N M eIn eOut b as).step)^[s.length + 1]
      (some { l := some (.inr .drainA), var := (M.initialState, none),
              stk := mk M [] [] s (fun _ => []) }) =
      some (haltList (N M eIn eOut b as) as) := by
  induction s with
  | nil =>
    change some (TM2.stepAux (prg M eIn eOut b as (.inr .drainA)) (M.initialState, none)
      (mk M [] [] [] (fun _ => []))) = some (haltList (N M eIn eOut b as) as)
    dsimp only [prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList]
    rw [stepAux_pushList]
    dsimp only [TM2.stepAux, List.reverse_reverse, List.append_nil]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _) | j
    · simp [N, mk, update]
    · simp [N, mk, update]
    · simp [N, mk, update]
    · by_cases hj : j = M.k₁
      · subst hj; simp [N, mk, update]; try rfl
      · simp [N, mk, update, hj]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut b as).step
        (some { l := some (.inr .drainA), var := (M.initialState, none),
                stk := mk M [] [] (c :: cs) (fun _ => []) }) =
        some { l := some (.inr .drainA), var := (M.initialState, none),
               stk := mk M [] [] cs (fun _ => []) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _) | _ <;> simp [mk, update]
    rw [h1]
    exact ih

private lemma run_copyX (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (s : List Bool) (t : List (M.Γ M.k₁)) :
    (flip bind (N M eIn eOut b as).step)^[s.length + 1]
      (some { l := some (.inr .copyX), var := (M.initialState, none),
              stk := mk M [] [] s (update (fun _ => []) M.k₁ t) }) =
      some (haltList (N M eIn eOut b as) (s.reverse.map eOut.symm ++ t)) := by
  induction s generalizing t with
  | nil =>
    dsimp only [Function.iterate_one, flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N,
      prg, TM2.stepAux, mk, List.head?, List.tail, Option.isSome, cond, haltList,
      List.reverse_nil, List.map_nil, List.nil_append]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
    rcases j with (_ | _ | _) | j
    · simp [N, mk, update]
    · simp [N, mk, update]
    · simp [N, mk, update]
    · by_cases hj : j = M.k₁
      · subst hj; simp [N, mk, update]; try rfl
      · simp [N, mk, update, hj]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (N M eIn eOut b as).step
        (some { l := some (.inr .copyX), var := (M.initialState, none),
                stk := mk M [] [] (c :: cs) (update (fun _ => []) M.k₁ t) }) =
        some { l := some (.inr .copyX), var := (M.initialState, none),
               stk := mk M [] [] cs (update (fun _ => []) M.k₁ (eOut.symm c :: t)) } := by
      dsimp only [flip, Bind.bind, Option.bind, FinTM2.step, TM2.step, N, prg, TM2.stepAux,
        mk, List.head?, List.tail, Option.isSome, Option.getD, cond]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext j
      rcases j with (_ | _ | _) | j
      · simp [mk, update]
      · simp [mk, update]
      · simp [mk, update]
      · by_cases hj : j = M.k₁
        · subst hj; simp [mk, update]
        · simp [mk, update, hj]
    rw [h1, ih]
    simp

private lemma lC_initList (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (sav l : List Bool) :
    ({ l := some (.inl M.main), var := (M.initialState, none),
       stk := mk M [] [] sav (update (fun _ => []) M.k₀ (l.map eIn.symm)) } :
      (N M eIn eOut b as).Cfg) =
      lC M eIn eOut b as sav (initList M (l.map eIn.invFun)) := by
  simp only [initList, lC]
  congr 1; funext j; rcases j with (_ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · by_cases h : j = M.k₀
    · subst h; simp [mk, update]
    · simp [mk, update, h]

private lemma lC_haltList (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (b : Bool) (as : List (M.Γ M.k₁)) (sav : List Bool) (d : Bool) :
    lC M eIn eOut b as sav (haltList M [eOut.symm d]) =
      { l := some (.inr (if d = b then .drainA else .copyX)),
        var := (M.initialState, none),
        stk := mk M [] [] sav (fun _ => []) } := by
  have hst : (haltList M [eOut.symm d]).stk M.k₁ = [eOut.symm d] := by
    simp [haltList]
  change (match (haltList M [eOut.symm d]).stk M.k₁ with
    | [] => _ | x :: rest => _) = _
  rw [hst]
  simp only [Equiv.apply_symm_apply]
  apply congrArg (TM2.Cfg.mk _ _); funext j; rcases j with (_ | _ | _) | j
  · rfl
  · rfl
  · rfl
  · by_cases h : j = M.k₁
    · subst h; simp [mk, update]
    · simp [mk, update, haltList, h]

end OMA.PneNPR17H3

open OMA.PneNPR17H3 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17.H3 := by
  intro D ⟨M⟩ b a
  let as := (bitEncode a).map M.outputAlphabet.invFun
  refine ⟨{
    tm := N M.tm M.inputAlphabet M.outputAlphabet b as
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := 3 * X + 3 + M.time
    outputsFun := fun x => ?_
  }⟩
  change TM2OutputsInTime (N M.tm M.inputAlphabet M.outputAlphabet b as)
    (List.map id (bitEncode x))
    (some (List.map M.outputAlphabet.invFun (bitEncode (if D x = b then a else x))))
    ((3 * X + 3 + M.time).eval (bitEncode x).length)
  erw [List.map_id]
  suffices hEx : ∃ n ≤ (3 * X + 3 + M.time).eval (bitEncode x).length,
      (flip bind (N M.tm M.inputAlphabet M.outputAlphabet b as).step)^[n]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet b as) (bitEncode x))) =
      some (haltList (N M.tm M.inputAlphabet M.outputAlphabet b as)
        (List.map M.outputAlphabet.invFun (bitEncode (if D x = b then a else x)))) by
    exact Classical.choice (let ⟨n, hle, hn⟩ := hEx; ⟨⟨⟨n, hn⟩, hle⟩⟩)
  obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun x
  obtain ⟨m, hmk, hm, hall⟩ := min_steps_active M.tm
    (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x)))
    (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (D x)))) rfl k hk
  have hinit : initList (N M.tm M.inputAlphabet M.outputAlphabet b as) (bitEncode x) =
      { l := some (.inr .cp), var := (M.tm.initialState, none),
        stk := mk M.tm (bitEncode x) [] [] (fun _ => []) } := by
    simp only [initList, N]; congr 1; funext j; rcases j with (_ | _ | _) | _ <;> rfl
  have h1 := run_cp M.tm M.inputAlphabet M.outputAlphabet b as (bitEncode x) [] []
  simp only [List.append_nil] at h1
  have h2 := run_mv M.tm M.inputAlphabet M.outputAlphabet b as (bitEncode x).reverse
    (bitEncode x).reverse []
  have hupd0 : update (fun _ => []) M.tm.k₀ ([] : List (M.tm.Γ M.tm.k₀)) = fun _ => [] := by
    funext j; by_cases h : j = M.tm.k₀
    · subst h; simp [update]
    · simp [update, h]
  rw [hupd0, List.reverse_reverse, List.append_nil, lC_initList] at h2
  have h3 := iter_lC M.tm M.inputAlphabet M.outputAlphabet b as (bitEncode x).reverse m _ _ hm hall
  have hDx : List.map M.outputAlphabet.invFun (bitEncode (D x)) =
      [M.outputAlphabet.symm (D x)] := rfl
  rw [hDx, lC_haltList] at h3
  have hupd1 : update (fun _ => []) M.tm.k₁ ([] : List (M.tm.Γ M.tm.k₁)) = fun _ => [] := by
    funext j; by_cases h : j = M.tm.k₁
    · subst h; simp [update]
    · simp [update, h]
  by_cases hdb : D x = b
  · rw [if_pos hdb] at h3 ⊢
    have h4 := run_drainA M.tm M.inputAlphabet M.outputAlphabet b as (bitEncode x).reverse
    have hrun : (flip bind (N M.tm M.inputAlphabet M.outputAlphabet b as).step)^[
        ((bitEncode x).reverse.length + 1) + m +
        ((bitEncode x).reverse.length + 1) + ((bitEncode x).length + 1)]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet b as) (bitEncode x))) =
        some (haltList (N M.tm M.inputAlphabet M.outputAlphabet b as)
          (List.map M.outputAlphabet.invFun (bitEncode a))) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3]
      exact h4
    refine ⟨_, ?_, hrun⟩
    have hk_le : k ≤ M.time.eval (bitEncode x).length := hkl
    simp only [List.length_reverse, eval_add, eval_mul, eval_ofNat, eval_X]
    omega
  · rw [if_neg hdb] at h3 ⊢
    have h4 := run_copyX M.tm M.inputAlphabet M.outputAlphabet b as (bitEncode x).reverse []
    rw [hupd1, List.reverse_reverse, List.append_nil] at h4
    have hrun : (flip bind (N M.tm M.inputAlphabet M.outputAlphabet b as).step)^[
        ((bitEncode x).reverse.length + 1) + m +
        ((bitEncode x).reverse.length + 1) + ((bitEncode x).length + 1)]
        (some (initList (N M.tm M.inputAlphabet M.outputAlphabet b as) (bitEncode x))) =
        some (haltList (N M.tm M.inputAlphabet M.outputAlphabet b as)
          (List.map M.outputAlphabet.invFun (bitEncode x))) := by
      rw [hinit, Function.iterate_add_apply, h1, Function.iterate_add_apply, h2,
        Function.iterate_add_apply, h3]
      exact h4
    refine ⟨_, ?_, hrun⟩
    have hk_le : k ≤ M.time.eval (bitEncode x).length := hkl
    simp only [List.length_reverse, eval_add, eval_mul, eval_ofNat, eval_X]
    omega
