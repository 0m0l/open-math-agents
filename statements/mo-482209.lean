import Mathlib

/-!
# A moment counterexample for a linear SDE with random coefficients

Source: https://mathoverflow.net/questions/482209

The independent moment question has a counterexample on [0,1] with
scalar initial value 1 and B=C=D=0. Take the sample index n to be
geometric with mass (1-exp(-1))*exp(-n), and put A_t(n)=n. The index is
known at time zero. This law can be put on an independent factor
of a Brownian probability space, so the coefficient and solution
remain adapted; the Brownian term is zero, and the equation is
verified as a pathwise ordinary differential equation.

For the discrete law, finite expectation of a nonnegative function
means summability of its mass times its value. A has all polynomial
moments and at least one strictly positive exponential moment. Even
the first moment of X at time 1, hence of its supremum, is infinite.
This also refutes the exponential-moment suggestion when it means
finiteness at some positive exponential rate.
-/

namespace OMA.S_mo_482209

noncomputable def mass (n : ℕ) : ℝ :=
  (1 - Real.exp (-1)) * Real.exp (-(n : ℝ))

def drift (n : ℕ) (_t : ℝ) : ℝ := n

noncomputable def solution (n : ℕ) (t : ℝ) : ℝ := Real.exp ((n : ℝ) * t)

theorem main :
    (∀ n, 0 < mass n) ∧ HasSum mass 1 ∧
    (∀ n, Continuous (drift n) ∧ solution n 0 = 1 ∧
      ∀ t : ℝ, HasDerivAt (solution n) (drift n t * solution n t) t) ∧
    (∀ N : ℕ, Summable (fun n => mass n * |drift n 1|^N)) ∧
    (∃ c : ℝ, 0 < c ∧ Summable (fun n => mass n * Real.exp (c * |drift n 1|))) ∧
    ¬ Summable (fun n => mass n * |solution n 1|) := by
  sorry

end OMA.S_mo_482209
