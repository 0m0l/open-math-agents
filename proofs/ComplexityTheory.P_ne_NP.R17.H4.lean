import OMAReductions.R_ComplexityTheory_P_ne_NP_R17

-- Step ComplexityTheory.P_ne_NP.R17.H4: empty-check verifier is in P
-- Credit: @TunaTuskW

open Computability Turing ComplexityTheory BitstringEncoding Function Polynomial

namespace OMA.PneNPR17H4

private inductive Lab | start | skip | drain deriving DecidableEq

private instance : Fintype Lab :=
  ⟨{.start, .skip, .drain}, by rintro (_ | _ | _) <;> simp⟩

private def prg (b : Bool) : Lab → TM2.Stmt (fun _ : Bool => Bool) Lab (Option Bool)
  | .start =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ _ => none) <| .goto fun _ => .skip)
        (.peek false (fun _ o => o) <|
          .push true (fun v => (true == b) && v.isNone) <|
            .goto fun _ => .drain)
  | .skip =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ _ => none) <| .goto fun _ => .skip)
        (.peek false (fun _ o => o) <|
          .push true (fun v => (false == b) && v.isNone) <|
            .goto fun _ => .drain)
  | .drain =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => .drain)
        .halt

private def M (b : Bool) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Lab
    main := .start
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prg b }

private def mkStk (s0 s1 : List Bool) : ∀ k : Bool, List Bool
  | false => s0
  | true => s1

@[simp] private lemma upd_false (s0 s1 s0' : List Bool) :
    update (mkStk s0 s1) false s0' = mkStk s0' s1 := by
  funext k; cases k <;> rfl

@[simp] private lemma upd_true (s0 s1 s1' : List Bool) :
    update (mkStk s0 s1) true s1' = mkStk s0 s1' := by
  funext k; cases k <;> rfl

private lemma run_drain (b : Bool) (s0 s1 : List Bool) (v : Option Bool) :
    (flip bind (M b).step)^[s0.length + 1]
      (some { l := some .drain, var := v, stk := mkStk s0 s1 }) =
      some { l := none, var := none, stk := mkStk [] s1 } := by
  induction s0 generalizing v with
  | nil =>
    simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, mkStk]
    congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (M b).step
        (some { l := some .drain, var := v, stk := mkStk (c :: cs) s1 }) =
        some { l := some .drain, var := some c, stk := mkStk cs s1 } := by
      simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, mkStk]
      congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
    rw [h1]
    exact ih (some c)

private lemma run_skip (b : Bool) (l rest : List Bool) (v : Option Bool) :
    (flip bind (M b).step)^[l.length + 1]
      (some { l := some .skip, var := v, stk := mkStk (delimit l ++ rest) [] }) =
      some { l := some .drain, var := rest.head?,
             stk := mkStk rest [(false == b) && rest.head?.isNone] } := by
  induction l generalizing v with
  | nil =>
    simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, delimit, mkStk]
    congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
  | cons c cs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have h1 : flip bind (M b).step
        (some { l := some .skip, var := v, stk := mkStk (delimit (c :: cs) ++ rest) [] }) =
        some { l := some .skip, var := none, stk := mkStk (delimit cs ++ rest) [] } := by
      simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, delimit, mkStk]
      congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
    rw [h1]
    exact ih none

private lemma bitEncode_list_isEmpty (w : List Bool) :
    (bitEncode w).head?.isNone = w.isEmpty := by
  cases w with
  | nil => rfl
  | cons c ws =>
    have h : bitEncode (c :: ws) = true :: c :: false :: bitEncode ws := rfl
    rw [h]
    rfl

end OMA.PneNPR17H4

open OMA.PneNPR17H4 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17.H4 := by
  intro b
  refine ⟨{
    tm := M b
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := X + 3
    outputsFun := fun xw => ?_
  }⟩
  rcases xw with ⟨x, w⟩
  change Turing.TM2OutputsInTime (M b)
    (List.map id (delimit (bitEncode x) ++ bitEncode w))
    (some (List.map id [(x.isEmpty == b) && w.isEmpty]))
    ((X + 3).eval (delimit (bitEncode x) ++ bitEncode w).length)
  erw [List.map_id, List.map_id]
  have hinit : initList (M b) (delimit (bitEncode x) ++ bitEncode w) =
      { l := some .start, var := none,
        stk := mkStk (delimit (bitEncode x) ++ bitEncode w) [] } := by
    simp only [initList, M]; congr 1; funext k; cases k <;> rfl
  have hhalt : ∀ out : Bool, haltList (M b) [out] =
      { l := none, var := none, stk := mkStk [] [out] } := by
    intro out; simp only [haltList, M]; congr 1; funext k; cases k <;> rfl
  cases x with
  | nil =>
    have hbe : bitEncode ([] : List Bool) = [] := rfl
    have h1 : flip bind (M b).step
        (some { l := some .start, var := none, stk := mkStk (delimit [] ++ bitEncode w) [] }) =
        some { l := some .drain, var := (bitEncode w).head?,
               stk := mkStk (bitEncode w) [(true == b) && (bitEncode w).head?.isNone] } := by
      simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, delimit, mkStk, Function.update_self]
      congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
    have hrun : (flip bind (M b).step)^[(bitEncode w).length + 2]
        (some (initList (M b) (delimit (bitEncode ([] : List Bool)) ++ bitEncode w))) =
        some (haltList (M b) [(([] : List Bool).isEmpty == b) && w.isEmpty]) := by
      rw [hinit, hhalt, hbe]
      rw [show (bitEncode w).length + 2 = ((bitEncode w).length + 1) + 1 by omega,
        Function.iterate_succ_apply, h1, bitEncode_list_isEmpty]
      exact run_drain b (bitEncode w) [(true == b) && w.isEmpty] (bitEncode w).head?
    refine ⟨⟨(bitEncode w).length + 2, hrun⟩, ?_⟩
    change (bitEncode w).length + 2 ≤ _
    rw [hbe]
    simp [delimit]
  | cons c xs =>
    have hbe : bitEncode (c :: xs) = true :: (c :: false :: bitEncode xs) := rfl
    set l' := c :: false :: bitEncode xs
    have h1 : flip bind (M b).step
        (some { l := some .start, var := none,
                stk := mkStk (delimit (true :: l') ++ bitEncode w) [] }) =
        some { l := some .skip, var := none,
               stk := mkStk (delimit l' ++ bitEncode w) [] } := by
      simp [flip, Bind.bind, Option.bind, M, FinTM2.step, TM2.step, prg, TM2.stepAux, delimit, mkStk, Function.update_self]
      congr 1; congr 1; funext k; cases k <;> simp [mkStk, Function.update]
    have h2 := run_skip b l' (bitEncode w) none
    have h3 := run_drain b (bitEncode w) [(false == b) && w.isEmpty] (bitEncode w).head?
    rw [bitEncode_list_isEmpty] at h2
    have hrun : (flip bind (M b).step)^[(bitEncode w).length + 1 + (l'.length + 1) + 1]
        (some (initList (M b) (delimit (bitEncode (c :: xs)) ++ bitEncode w))) =
        some (haltList (M b) [((c :: xs).isEmpty == b) && w.isEmpty]) := by
      rw [hinit, hhalt, hbe, Function.iterate_succ_apply, h1, Function.iterate_add_apply, h2]
      exact h3
    refine ⟨⟨(bitEncode w).length + 1 + (l'.length + 1) + 1, hrun⟩, ?_⟩
    change (bitEncode w).length + 1 + (l'.length + 1) + 1 ≤ _
    rw [hbe]
    simp only [eval_add, eval_X, eval_ofNat, List.length_append, length_delimit, List.length_cons]
    omega
