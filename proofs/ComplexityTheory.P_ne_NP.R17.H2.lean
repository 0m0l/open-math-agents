import OMAReductions.R_ComplexityTheory_P_ne_NP_R17

-- Step ComplexityTheory.P_ne_NP.R17.H2: if D is in P, then (if D x then a else b) is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function

namespace OMA.PneNPR17H2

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

private def liftStmt (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁)) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt M.Γ M.Λ (M.σ × Option Bool)
  | .push k f q => .push k (fun v => f v.1) (liftStmt M e as bs q)
  | .peek k f q => .peek k (fun v o => (f v.1 o, v.2)) (liftStmt M e as bs q)
  | .pop k f q => .pop k (fun v o => (f v.1 o, v.2)) (liftStmt M e as bs q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt M e as bs q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt M e as bs q₁) (liftStmt M e as bs q₂)
  | .goto f => .goto (fun v => f v.1)
  | .halt =>
    .pop M.k₁ (fun v o => (v.1, o.map e)) <|
      .branch (fun v => v.2 == some true)
        (pushList M.k₁ as.reverse (.load (fun v => (v.1, none)) .halt))
        (pushList M.k₁ bs.reverse (.load (fun v => (v.1, none)) .halt))

private def mkTM (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁)) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := M.K
    k₀ := M.k₀
    k₁ := M.k₁
    Γ := M.Γ
    Λ := M.Λ
    main := M.main
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := fun l => liftStmt M e as bs (M.m l) }

private def liftCfg (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁))
    (c : M.Cfg) : (mkTM M e as bs).Cfg :=
  match c.l with
  | some l => { l := some l, var := (c.var, none), stk := c.stk }
  | none =>
    match c.stk M.k₁ with
    | [] => { l := none, var := (c.var, none), stk := update c.stk M.k₁ bs }
    | x :: rest =>
      { l := none
        var := (c.var, none)
        stk := update c.stk M.k₁ ((if e x then as else bs) ++ rest) }

private lemma stepAux_lift (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁))
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M e as bs q) (v, none) S =
      liftCfg M e as bs (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    cases h : S k <;> simp only [List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons]
    · exact ih (f v none) (update S k [])
    · exact ih (f v (some _)) (update S k _)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    simp [liftStmt, TM2.stepAux, liftCfg]; rfl
  | halt =>
    simp only [liftStmt, TM2.stepAux, liftCfg]
    cases h : S M.k₁ with
    | nil =>
      simp [stepAux_pushList, List.reverse_reverse, update_idem, update_self, TM2.stepAux]; rfl
    | cons x rest =>
      cases hex : e x <;>
        (simp [hex, stepAux_pushList, List.reverse_reverse, update_idem, update_self, TM2.stepAux]; rfl)

private lemma step_lift (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁))
    (c : M.Cfg) :
    (mkTM M e as bs).step (liftCfg M e as bs c) =
      Option.map (liftCfg M e as bs) (M.step c) := by
  rcases c with ⟨_ | l, var, stk⟩
  · simp only [liftCfg, FinTM2.step, TM2.step]
    cases stk M.k₁ <;> rfl
  · simp only [liftCfg, FinTM2.step, TM2.step, Option.map_some, mkTM]
    exact congrArg some (stepAux_lift M e as bs (M.m l) var stk)

private lemma iter_lift (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (as bs : List (M.Γ M.k₁))
    (n : ℕ) (oc : Option M.Cfg) :
    (flip bind (mkTM M e as bs).step)^[n] (Option.map (liftCfg M e as bs) oc) =
      Option.map (liftCfg M e as bs) ((flip bind M.step)^[n] oc) := by
  induction n generalizing oc with
  | zero => rfl
  | succ n ih =>
    cases oc with
    | none =>
      exact ih none
    | some c =>
      change (flip bind (mkTM M e as bs).step)^[n] ((mkTM M e as bs).step (liftCfg M e as bs c)) =
        Option.map (liftCfg M e as bs) ((flip bind M.step)^[n] (M.step c))
      rw [step_lift]
      exact ih (M.step c)

end OMA.PneNPR17H2

open OMA.PneNPR17H2 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17.H2 := by
  intro D ⟨M⟩ a b
  let as := (bitEncode a).map M.outputAlphabet.invFun
  let bs := (bitEncode b).map M.outputAlphabet.invFun
  refine ⟨{
    tm := mkTM M.tm M.outputAlphabet as bs
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun x => ?_
  }⟩
  obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun x
  have hinit : initList (mkTM M.tm M.outputAlphabet as bs)
      (List.map M.inputAlphabet.invFun (bitEncode x)) =
      liftCfg M.tm M.outputAlphabet as bs
        (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) := rfl
  have hhalt : liftCfg M.tm M.outputAlphabet as bs
      (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (D x)))) =
      haltList (mkTM M.tm M.outputAlphabet as bs)
        (List.map M.outputAlphabet.invFun (bitEncode (if D x = true then a else b))) := by
    have hDx : List.map M.outputAlphabet.invFun (bitEncode (D x)) =
        [M.outputAlphabet.symm (D x)] := rfl
    simp only [haltList, liftCfg, mkTM, hDx]
    cases h : D x <;>
      · simp [as, bs]
        congr 1; funext j; by_cases hj : j = M.tm.k₁
        · subst hj; simp [update]; rfl
        · simp [update, hj]
  have hstep := iter_lift M.tm M.outputAlphabet as bs k
    (some (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))))
  have hres : (flip bind (mkTM M.tm M.outputAlphabet as bs).step)^[k]
      (some (initList (mkTM M.tm M.outputAlphabet as bs)
        (List.map M.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList (mkTM M.tm M.outputAlphabet as bs)
        (List.map M.outputAlphabet.invFun (bitEncode (if D x = true then a else b)))) := by
    rw [hinit]
    exact hstep.trans ((congrArg (Option.map (liftCfg M.tm M.outputAlphabet as bs)) hk).trans
      (congrArg some hhalt))
  exact ⟨⟨k, hres⟩, hkl⟩
