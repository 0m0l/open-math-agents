import OMAReductions.R_opg_p_vs_np_R9

-- Credit: @mcmorrod-web

open Computability Turing StateTransition OMA.S_opg_p_vs_np TM2.Stmt

private lemma uU (a b : List Bool) : Function.update (fun _ : Unit => a) () b = fun _ => b := by
  funext ⟨⟩; simp

private abbrev tm (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Option Bool
  main := some b
  σ := Option Bool
  initialState := none
  m
    | some r =>
      pop () (fun _ o => o) <|
      branch (· == some false)
        (pop () (fun _ o => o) <|
          branch Option.isNone
            (push () (fun _ => r) <| load (fun _ => none) halt)
            (load (fun _ => none) <| goto (fun _ => none)))
        (pop () (fun _ _ => none) <| goto (fun _ => some (!b)))
    | none =>
      pop () (fun _ o => o) <|
      branch Option.isNone
        (push () (fun _ => false) <| load (fun _ => none) halt)
        (load (fun _ => none) <| goto (fun _ => none))

private lemma dE (b : Bool) (s : List Bool) :
    (flip bind (tm b).step)^[s.length + 1] (some ⟨some none, none, fun _ => s⟩) =
      some ⟨none, none, fun _ => [false]⟩ := by
  induction s with
  | nil =>
    change some (TM2.stepAux ((tm b).m none) none (fun _ => [])) = _
    simp [tm, TM2.stepAux, uU]; rfl
  | cons c cs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : (tm b).step ⟨some none, none, fun _ => c :: cs⟩ = some ⟨some none, none, fun _ => cs⟩ := by
      change some (TM2.stepAux ((tm b).m none) none (fun _ => c :: cs)) = _
      simp [tm, TM2.stepAux, uU]; rfl
    change (flip bind (tm b).step)^[cs.length + 1] ((tm b).step ⟨some none, none, fun _ => c :: cs⟩) = _
    rw [h, ih]

private lemma sE (b r : Bool) (x w : List Bool) :
    (flip bind (tm b).step)^[x.length + w.length + 1]
      (some ⟨some (some r), none, fun _ => encodeBitsWithEnd x ++ w⟩) =
      some ⟨none, none, fun _ => [(if x.isEmpty then r else !b) && w.isEmpty]⟩ := by
  induction x generalizing r with
  | nil =>
    cases w with
    | nil =>
      change some (TM2.stepAux ((tm b).m (some r)) none (fun _ => [false])) = _
      simp [tm, TM2.stepAux, uU]; rfl
    | cons c cs =>
      have h : (tm b).step ⟨some (some r), none, fun _ => false :: c :: cs⟩ = some ⟨some none, none, fun _ => cs⟩ := by
        change some (TM2.stepAux ((tm b).m (some r)) none (fun _ => false :: c :: cs)) = _
        simp [tm, TM2.stepAux, uU]; rfl
      rw [show [].length + (c :: cs).length + 1 = (cs.length + 1) + 1 by simp, Function.iterate_succ_apply]
      change (flip bind (tm b).step)^[cs.length + 1] ((tm b).step ⟨some (some r), none, fun _ => false :: c :: cs⟩) = _
      rw [h, dE b cs]; simp
  | cons a xs ih =>
    have h : (tm b).step ⟨some (some r), none, fun _ => true :: a :: (encodeBitsWithEnd xs ++ w)⟩ =
        some ⟨some (some (!b)), none, fun _ => encodeBitsWithEnd xs ++ w⟩ := by
      change some (TM2.stepAux ((tm b).m (some r)) none (fun _ => true :: a :: (encodeBitsWithEnd xs ++ w))) = _
      simp [tm, TM2.stepAux, uU]; rfl
    rw [show (a :: xs).length + w.length + 1 = (xs.length + w.length + 1) + 1 by simp [Nat.add_right_comm], Function.iterate_succ_apply]
    change (flip bind (tm b).step)^[xs.length + w.length + 1] ((tm b).step ⟨some (some r), none, fun _ => true :: a :: (encodeBitsWithEnd xs ++ w)⟩) = _
    rw [h, ih (!b)]
    cases xs <;> simp

theorem OMA.solution : OMA.R_opg_p_vs_np_R9.H4 := fun b =>
  ⟨{ tm := tm b
     inputAlphabet := Equiv.refl Bool
     outputAlphabet := Equiv.refl Bool
     time := Polynomial.X
     outputsFun := fun ⟨x, w⟩ =>
       { steps := x.length + w.length + 1
         evals_in_steps := by
           have h := sE b b x w
           have hb : (if x.isEmpty then b else !b) = (x.isEmpty == b) := by cases x <;> cases b <;> rfl
           rw [hb] at h
           simpa [initList, haltList, encodeBitPair, encodeBool, Equiv.refl_symm, List.map_id] using h
         steps_le_m := by
           have hl : ∀ l, l.length + 1 ≤ (encodeBitsWithEnd l).length := fun l => by
             induction l <;> simp [encodeBitsWithEnd] <;> omega
           have := hl x
           simp only [Polynomial.eval_X, encodeBitPair, List.length_append]
           omega } }⟩
