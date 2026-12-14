import OMAStatements.S_mo_202036
import Mathlib
open Polynomial OMA.S_mo_202036 in
theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  have e0 : P 0 = 1 := rfl
  have e1 : P 1 = X + 2 := by
    show (1 + X) * 1 + 1 = (X + 2 : R)
    ring
  have hrec : ∀ n, P (n+2) = (X + 2) * P (n+1) - P n := by
    intro n
    simp only [P, walks]
    ring
  have cass : ∀ n, P n * P (n+2) = P (n+1)^2 - 1 := by
    intro n
    induction n with
    | zero =>
      have h2 : P 2 = (X + 2) * P 1 - P 0 := hrec 0
      rw [h2, e1, e0]
      ring
    | succ n ih =>
      have h1 : P (n+3) = (X+2) * P (n+2) - P (n+1) := hrec (n+1)
      have h2 : P (n+2) = (X+2) * P (n+1) - P n := hrec n
      show P (n+1) * P (n+3) = P (n+2)^2 - 1
      linear_combination ih - P (n+2) * h2 + P (n+1) * h1
  have comp : ∀ n, (∃ f : R, P n = f.comp (P 1)) ∧ (∃ f : R, P (n+1) = f.comp (P 1)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨1, by simp [e0]⟩, ⟨X, by simp⟩⟩
    | succ n ih =>
      obtain ⟨⟨f0, hf0⟩, ⟨f1, hf1⟩⟩ := ih
      refine ⟨⟨f1, hf1⟩, ⟨X * f1 - f0, ?_⟩⟩
      have h2 : P (n+2) = (X+2) * P (n+1) - P n := hrec n
      show P (n+2) = _
      rw [h2, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ← hf0, ← hf1, e1]
  have ev : ∀ n, (P n).eval 0 = (n:ℤ) + 1 ∧ (P (n+1)).eval 0 = (n:ℤ) + 2 := by
    intro n
    induction n with
    | zero => simp [e0, e1]
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      have h2 : P (n+2) = (X+2) * P (n+1) - P n := hrec n
      show (P (n+2)).eval 0 = _
      rw [h2, eval_sub, eval_mul, ih.1, ih.2]
      simp <;> ring
  refine ⟨e0, e1, fun n => ⟨?_, (comp n).1, cass n⟩, ?_⟩
  · intro h
    have := (ev n).1
    rw [h, eval_zero] at this
    omega
  · rintro ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval (fun _ => (0:ℤ))) hg
    simp at this
