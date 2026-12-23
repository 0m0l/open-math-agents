import Mathlib

/-! Problem using finite difference to solve a initial value problem
https://mathoverflow.net/questions/103137

A spatial mechanism independent of the time integrator: on an even periodic
mesh the fourth-order centered semidiscretization admits spurious stationary
grid-scale oscillations in the film height. Use integer-indexed periodic lifts.
-/
namespace OMA.S_mo_103137

noncomputable def d1 (s : ℝ) (u : ℤ → ℝ) (i : ℤ) :=
  (u (i-2) - 8*u (i-1) + 8*u (i+1) - u (i+2))/(12*s)

noncomputable def d3 (s : ℝ) (u : ℤ → ℝ) (i : ℤ) :=
  (u (i-3) - 8*u (i-2) + 13*u (i-1) - 13*u (i+1) + 8*u (i+2) - u (i+3))/(8*s^3)

noncomputable def rhs (s t : ℝ) (h q : ℤ → ℝ) (i : ℤ) : ℝ × ℝ :=
  (-d1 s q i, -d1 s (fun j => 6*q j^2/(5*h j)) i - 3*q i/(h i)^2 + h i*d3 s h i - (1+10*Real.cos (Real.pi*t))*h i*d1 s h i)

theorem main : ∀ (n : ℕ), 4 ≤ n → ∀ (a b : ℝ), 0 < a → a < b →
  ∃ h : ℤ → ℝ, Function.Periodic h (2*(n : ℤ)) ∧
    (∀ i : ℤ, h (2*i) = a ∧ h (2*i+1) = b) ∧
    ∀ (t : ℝ) (i : ℤ), rhs (10/(2*(n : ℝ))) t h (fun _ => 0) i = (0,0) := by sorry

end OMA.S_mo_103137
