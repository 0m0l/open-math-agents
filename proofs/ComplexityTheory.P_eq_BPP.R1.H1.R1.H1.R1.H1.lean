import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @wqty123

open ComplexityTheory
open Turing
open Turing.TM2.Stmt

abbrev eraseMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := true
  m _ := pop () (fun _ h => h.isSome) (branch (fun s => s) (goto fun _ => ()) (load (fun _ => true) halt))

lemma initList_stk (l : List Bool) :
    (Turing.initList eraseMachine l).stk = fun _ => l := by
  funext k
  cases k
  rfl

lemma haltList_stk (l : List Bool) :
    (Turing.haltList eraseMachine l).stk = fun _ => l := by
  funext k
  cases k
  rfl


lemma initList_eq (l : List (eraseMachine.Γ eraseMachine.k₀)) :
    Turing.initList eraseMachine l = ⟨some (show eraseMachine.Λ from ()), (show eraseMachine.σ from true), fun _ => l⟩ := by
  dsimp [Turing.initList]

lemma haltList_eq_nil :
    Turing.haltList eraseMachine ([] : List (eraseMachine.Γ eraseMachine.k₁)) =
      ⟨none, (show eraseMachine.σ from true), fun _ => ([] : List (eraseMachine.Γ eraseMachine.k₁))⟩ := by
  dsimp [Turing.haltList]


lemma step_cons (x : eraseMachine.Γ eraseMachine.k₀) (xs : List (eraseMachine.Γ eraseMachine.k₀)) :
    eraseMachine.step (Turing.initList eraseMachine (x :: xs)) =
      some (Turing.initList eraseMachine xs) := by
  erw [initList_eq (x :: xs), initList_eq xs]
  simp [Turing.FinTM2.step, Turing.TM2.step, eraseMachine, Turing.TM2.stepAux]
  congr 1

lemma step_nil :
    eraseMachine.step (Turing.initList eraseMachine []) =
      some (Turing.haltList eraseMachine []) := by
  erw [initList_eq ([] : List (eraseMachine.Γ eraseMachine.k₀)), haltList_eq_nil]
  simp [Turing.FinTM2.step, Turing.TM2.step, eraseMachine, Turing.TM2.stepAux]
  rfl


open StateTransition

def erase_outputs (l : List (eraseMachine.Γ eraseMachine.k₀)) :
    Turing.TM2OutputsInTime eraseMachine l (some []) (l.length + 1) := by
  induction l with
  | nil =>
      exact {
        steps := 1
        evals_in_steps := by
          change eraseMachine.step (Turing.initList eraseMachine []) =
            some (Turing.haltList eraseMachine [])
          exact step_nil
        steps_le_m := by simp
      }
  | cons x xs ih =>
      have hfirst : EvalsToInTime eraseMachine.step
          (Turing.initList eraseMachine (x :: xs)) (Turing.initList eraseMachine xs) 1 := {
        steps := 1
        evals_in_steps := by
          change eraseMachine.step (Turing.initList eraseMachine (x :: xs)) =
            some (Turing.initList eraseMachine xs)
          exact step_cons x xs
        steps_le_m := le_refl 1
      }
      have h := EvalsToInTime.trans eraseMachine.step 1 (xs.length + 1)
        (Turing.initList eraseMachine (x :: xs)) (Turing.initList eraseMachine xs)
        (some (Turing.haltList eraseMachine ([] : List (eraseMachine.Γ eraseMachine.k₁)))) hfirst ih
      show StateTransition.EvalsToInTime eraseMachine.step
        (Turing.initList eraseMachine (x :: xs))
        (some (Turing.haltList eraseMachine ([] : List (eraseMachine.Γ eraseMachine.k₁))))
        (xs.length + 2)
      exact h

noncomputable def emptyListPolyTime : Turing.TM2ComputableInPolyTime
    (BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode
    (BitstringEncoding.toEncoding (α := List Bool)).encode
    (fun _ => ([] : List Bool)) where
  tm := eraseMachine
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := Polynomial.X + 1
  outputsFun a := by
    rw [show BitstringEncoding.instList.encode ([] : List Bool) = [] from rfl]
    simpa using erase_outputs ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode a)

theorem emptyGeneratorPolyTime :
    ComplexityTheory.IsPolyTime (fun _ : List Bool × ℕ => ([] : List Bool)) :=
  ⟨emptyListPolyTime⟩

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1.H1 := by
  intro p R hpdeg hp0 hR
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpdeg
  have hcoeff : p.coeff 0 = 0 := by
    rw [hpC] at hp0
    simpa using hp0
  have hpz : p = 0 := by
    rw [hpC, hcoeff]
    simp
  refine ⟨1, (fun _ : List Bool × ℕ => ([] : List Bool)), emptyGeneratorPolyTime, ?_⟩
  intro x
  have hp_eval_zero : p.eval x.length = 0 := by
    rw [hpz]
    simp
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    simp [hp_eval_zero]
  · rw [hp_eval_zero]
    by_cases h : R (x, []) = true <;> simp [h]
