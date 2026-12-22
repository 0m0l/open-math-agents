import OMAReductions.R_mo_255318_R1
import Mathlib

-- Step mo-255318.R1.H2: hypothesis H2 of reduction mo-255318.R1
-- (a finite-state scan followed by a fixed output lookup is TM2-computable in polynomial time)

/-!
Construction. Two stacks indexed by \`Bool\`: \`false\` holds the input letters (alphabet \`A\`),
\`true\` receives the output (alphabet \`Γ\`). The internal state is \`S × Bool\`: the current
automaton state and a flag recording that the input stack was found empty. A single label
pops one letter per step and updates the automaton state. When the pop finds the stack empty,
the same step branches on the final automaton state (a finite branching tree over
\`Finset.univ.toList\`), pushes the fixed word \`enc (output s)\` onto the output stack,
resets the internal state to the initial one and halts. The machine therefore stops after
exactly \`|w| + 1\` steps, so the time polynomial is \`X + 1\`.
-/

namespace OMA.P_mo_255318_R1_H2

open Turing Computability StateTransition
open scoped Classical

/-- Stack alphabets: \`false\` is the input stack, \`true\` is the output stack. -/
abbrev alph (A Γ : Type) (k : Bool) : Type := Bool.rec (motive := fun _ => Type) A Γ k

section
variable {A S B Γ : Type} [Fintype A] [Fintype S] [Fintype Γ]

/-- Push the list \`l\` so that the output stack becomes \`l ++ old\`. -/
def pushList (l : List Γ) (q : TM2.Stmt (alph A Γ) Unit (S × Bool)) :
    TM2.Stmt (alph A Γ) Unit (S × Bool) :=
  match l with
  | [] => q
  | x :: xs => pushList xs (TM2.Stmt.push true (fun _ => (x : alph A Γ true)) q)

theorem pushList_spec (l : List Γ) (q : TM2.Stmt (alph A Γ) Unit (S × Bool)) (v : S × Bool)
    (st : ∀ k, List (alph A Γ k)) :
    TM2.stepAux (pushList l q) v st =
      TM2.stepAux q v (Function.update st true ((l : List (alph A Γ true)) ++ st true)) := by
  induction l generalizing q st with
  | nil =>
    simp only [pushList, List.nil_append, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList]
    rw [ih]
    simp only [TM2.stepAux, Function.update_self, Function.update_idem]
    rfl

/-- After the scan: branch on the final automaton state, emit its output word, reset, halt. -/
noncomputable def emit (initial : S) (output : S → B) (enc : B → List Γ) (L : List S) :
    TM2.Stmt (alph A Γ) Unit (S × Bool) :=
  match L with
  | [] => TM2.Stmt.halt
  | s :: L => TM2.Stmt.branch (fun v => decide (v.1 = s))
      (pushList (enc (output s)) (TM2.Stmt.load (fun _ => (initial, false)) TM2.Stmt.halt))
      (emit initial output enc L)

theorem emit_spec (initial : S) (output : S → B) (enc : B → List Γ) (L : List S) (s : S)
    (hs : s ∈ L) (b : Bool) (st : ∀ k, List (alph A Γ k)) :
    TM2.stepAux (emit initial output enc L) (s, b) st =
      ⟨none, (initial, false),
        Function.update st true ((enc (output s) : List (alph A Γ true)) ++ st true)⟩ := by
  induction L with
  | nil => simp at hs
  | cons t L ih =>
    by_cases hst : s = t
    · subst hst
      simp only [emit, TM2.stepAux, decide_true, cond_true]
      rw [pushList_spec]
      simp only [TM2.stepAux]
    · have hL : s ∈ L := by
        rcases List.mem_cons.mp hs with h | h
        · exact absurd h hst
        · exact h
      simp only [emit, TM2.stepAux, hst, decide_false, cond_false]
      exact ih hL

/-- The single program label. -/
noncomputable def prog (step : S → A → S) (initial : S) (output : S → B) (enc : B → List Γ) :
    TM2.Stmt (alph A Γ) Unit (S × Bool) :=
  TM2.Stmt.pop false
    (fun v a => Option.elim a (v.1, true) (fun x => (step v.1 (x : A), false)))
    (TM2.Stmt.branch (fun v => v.2)
      (emit initial output enc (Finset.univ : Finset S).toList)
      (TM2.Stmt.goto fun _ => ()))

/-- The bundled machine. -/
noncomputable abbrev machine (step : S → A → S) (initial : S) (output : S → B)
    (enc : B → List Γ) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alph A Γ
  Λ := Unit
  main := ()
  σ := S × Bool
  initialState := (initial, false)
  Γk₀Fin := (inferInstance : Fintype A)
  m := fun _ => prog step initial output enc

end

section
variable {A S B Γ : Type} [Fintype A] [Fintype S] [Fintype Γ]
  (step : S → A → S) (initial : S) (output : S → B) (enc : B → List Γ)

theorem scan_spec : ∀ (w : List A) (s : S) (b : Bool) (st : ∀ k, List (alph A Γ k)),
    st false = w →
    ∃ b' : Bool, (flip bind (machine step initial output enc).step)^[w.length]
        (some (TM2.Cfg.mk (some ()) (s, b) st : TM2.Cfg (alph A Γ) Unit (S × Bool))) =
      some (TM2.Cfg.mk (some ()) (w.foldl step s, b') (Function.update st false [])
        : TM2.Cfg (alph A Γ) Unit (S × Bool)) := by
  intro w
  induction w with
  | nil =>
    intro s b st hst
    refine ⟨b, ?_⟩
    simp only [List.length_nil, Function.iterate_zero, id, List.foldl_nil]
    rw [← hst, Function.update_eq_self]
    exact rfl
  | cons x w ih =>
    intro s b st hst
    obtain ⟨b', hb'⟩ := ih (step s x) false (Function.update st false (w : List (alph A Γ false))) (by simp)
    refine ⟨b', ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (machine step initial output enc).step
        (some (TM2.Cfg.mk (some ()) (s, b) st : TM2.Cfg (alph A Γ) Unit (S × Bool))) =
        some (TM2.Cfg.mk (some ()) (step s x, false) (Function.update st false w)
          : TM2.Cfg (alph A Γ) Unit (S × Bool)) := by
      change TM2.step (fun _ => prog step initial output enc) (TM2.Cfg.mk (some ()) (s, b) st) = _
      simp [TM2.step, prog, TM2.stepAux, hst]
    rw [h1]
    refine hb'.trans ?_
    congr 2
    all_goals first | rfl | exact Function.update_idem _ _ _

theorem final_step (s : S) (b : Bool) (st : ∀ k, List (alph A Γ k)) (hst : st false = []) :
    flip bind (machine step initial output enc).step
        (some (TM2.Cfg.mk (some ()) (s, b) st : TM2.Cfg (alph A Γ) Unit (S × Bool))) =
      some (TM2.Cfg.mk none (initial, false)
        (Function.update (Function.update st false []) true
          ((enc (output s) : List (alph A Γ true)) ++ (Function.update st false []) true))
        : TM2.Cfg (alph A Γ) Unit (S × Bool)) := by
  change TM2.step (fun _ => prog step initial output enc) (TM2.Cfg.mk (some ()) (s, b) st) = _
  have hmem : s ∈ (Finset.univ : Finset S).toList := Finset.mem_toList.mpr (Finset.mem_univ s)
  simp only [TM2.step, prog, TM2.stepAux, hst, List.head?_nil, Option.elim_none, cond_true,
    List.tail_nil]
  rw [emit_spec initial output enc _ s hmem]

end

end OMA.P_mo_255318_R1_H2

open Turing Computability StateTransition OMA.P_mo_255318_R1_H2 in
theorem OMA.solution : OMA.R_mo_255318_R1.H2 := by
  intro A S B Γ _ _ _ step initial output enc
  classical
  refine ⟨{ tm := machine step initial output enc
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl Γ
            time := Polynomial.X + 1
            outputsFun := fun w => ?_ }⟩
  have hin : List.map (Equiv.refl A).invFun (id w) = w := List.map_id w
  have hout : ∀ l : List Γ, List.map (Equiv.refl Γ).invFun l = l := fun l => List.map_id l
  erw [hin, hout]
  exact
    { steps := w.length + 1
      evals_in_steps := by
        rw [Function.iterate_succ_apply']
        have hinit : (initList (machine step initial output enc) w) =
            (TM2.Cfg.mk (some ()) (initial, false)
              (initList (machine step initial output enc) w).stk
              : TM2.Cfg (alph A Γ) Unit (S × Bool)) := rfl
        have hst : (initList (machine step initial output enc) w).stk false = w := rfl
        obtain ⟨b', hb'⟩ := scan_spec step initial output enc w initial false _ hst
        rw [hinit]
        erw [hb']
        refine (final_step step initial output enc _ b' _ (by simp)).trans ?_
        simp only [Option.map_some]
        congr 1
        show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
        congr 1
        funext k
        cases k <;> simp [initList, machine, Function.update]
      steps_le_m := by simp }
