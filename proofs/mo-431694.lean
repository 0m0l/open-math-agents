import OMAStatements.S_mo_431694
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_431694

namespace QuaternionFrame

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def form (p a b c : ℝ) : Mat :=
  (p / 2) • J₁ - (a / 2) • Jbar₁ - (b / 2) • Jbar₂ - (c / 2) • Jbar₃

lemma entry {A B : Mat} (h : A = B) (i j : Fin 4) : A i j = B i j :=
  congrArg (fun M : Mat => M i j) h

set_option maxHeartbeats 4000000 in
lemma recover (ω : Mat) (ht : ω.transpose = -ω)
    (hc : OMA.S_mo_431694.comm ω J₁ = 0) :
    ω = form (-ω 0 1 - ω 2 3) (ω 2 3 - ω 0 1) (-2 * ω 0 2) (-2 * ω 0 3) := by
  have x := entry hc 0 ⟨2, by decide⟩
  have y := entry hc 0 ⟨3, by decide⟩
  norm_num [OMA.S_mo_431694.comm, Matrix.mul_apply, Fin.sum_univ_succ, J₁] at x y
  ext i j
  have s := entry ht i j
  fin_cases i <;> fin_cases j <;>
    norm_num [form, J₁, Jbar₁, Jbar₂, Jbar₃] at s ⊢ <;> linarith! only [s, x, y]

lemma unique {p a b c q d e f : ℝ} (h : form q d e f = form p a b c) :
    q = p ∧ d = a ∧ e = b ∧ f = c := by
  have u := entry h 0 1
  have v := entry h ⟨2, by decide⟩ ⟨3, by decide⟩
  have w := entry h 0 ⟨2, by decide⟩
  have z := entry h 0 ⟨3, by decide⟩
  norm_num [form, J₁, Jbar₁, Jbar₂, Jbar₃] at u v w z
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end QuaternionFrame

open QuaternionFrame

set_option maxHeartbeats 16000000 in
theorem OMA.solution : type_of% @OMA.S_mo_431694.main := by
  refine ⟨?_, ?_, ?_, ?_, ?central, ?relations⟩
  case' central =>
    intro ω ht
    constructor
    · intro hc
      exact ⟨-ω 0 1 - ω 2 3, ω 2 3 - ω 0 1, -2 * ω 0 2, -2 * ω 0 3, recover ω ht hc⟩
    rintro ⟨p, a, b, c, rfl⟩
  case' relations =>
    intro p a b c
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?uniq⟩
    case uniq =>
      intro q d e f h
      exact QuaternionFrame.unique h
  all_goals repeat' apply And.intro
  all_goals ext i j
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_431694.comm, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply, J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃] <;> ring
