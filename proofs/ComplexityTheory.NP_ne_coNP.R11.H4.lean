import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11

/-
Read the tag of the second component with a single stack. In scan mode each
iteration consumes one escaped bit of the first block. At the terminator,
skip the witness's first marker and read the following bit, defaulting to
false on an empty stack. The two remaining labels remember this answer
while emptying the stack, so no auxiliary stacks have to be restored.
-/

open Turing ComplexityTheory BitstringEncoding

namespace WitnessTag

private def machine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Option Bool
  main := none
  σ := Bool
  initialState := false
  m
    | none =>
      .pop () (fun _ x => x.getD false) <|
        .branch id
          (.pop () (fun _ _ => false) (.goto (fun _ => none)))
          (.pop () (fun _ _ => false)
            (.pop () (fun _ x => x.getD false) (.goto some)))
    | some b =>
      .pop () (fun _ x => x.isSome) <|
        .branch id
          (.load (fun _ => b) (.goto (fun _ => some b)))
          (.push () (fun _ => b) .halt)

private def cfg (q : Option Bool) (s : List Bool) : machine.Cfg :=
  (⟨some q, q.getD false, fun _ => s⟩ : TM2.Cfg (fun _ : Unit => Bool) (Option Bool) Bool)

private def tick : Option machine.Cfg → Option machine.Cfg := flip bind machine.step

private lemma drain (b : Bool) (s : List Bool) :
    tick^[s.length + 1] (some (cfg (some b) s)) = some (haltList machine [b]) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih

private lemma scan (u w : List Bool) :
    tick^[(bitEncode w).tail.tail.length + 2 + u.length]
      (some (cfg none (delimit u ++ bitEncode w))) =
        some (haltList machine [w.headD false]) := by
  induction u with
  | nil =>
    rw [List.length_nil, Nat.add_zero, show (bitEncode w).tail.tail.length + 2 =
      Nat.succ ((bitEncode w).tail.tail.length + 1) from rfl, Function.iterate_succ_apply]
    cases w with
    | nil => exact drain false []
    | cons b w => exact drain b (false :: bitEncode w)
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc, Function.iterate_succ_apply]
    exact ih

theorem readsTag :
    IsPolyTime (fun xw : List Bool × List Bool => xw.2.headD false) := by
  refine ⟨⟨⟨machine, Equiv.refl Bool, Equiv.refl Bool⟩, Polynomial.X + 1, ?_⟩⟩
  rintro ⟨x, w⟩
  refine { steps := (bitEncode w).tail.tail.length + 2 + (bitEncode x).length
           evals_in_steps := ?_
           steps_le_m := ?_ }
  · change tick^[_] (some (cfg none (List.map id (bitEncode (x, w))))) =
      some (haltList machine [w.headD false])
    rw [List.map_id]
    exact scan (bitEncode x) w
  · change _ ≤ Polynomial.eval (delimit (bitEncode x) ++ bitEncode w).length
      (Polynomial.X + (1 : Polynomial ℕ))
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        List.length_append, length_delimit, List.length_tail, List.length_tail]
    omega

end WitnessTag

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R11.H4 :=
  WitnessTag.readsTag
