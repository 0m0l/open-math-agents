import OMAStatements.S_arxiv_2210_06768
import Mathlib

open MeasureTheory

/-!
# Reduction R1 for the irrationality of the Euler-Gompertz constant

The Euler-Gompertz constant is

  gamma_E = integral over (0, infinity) of exp (-t) / (t + 1) dt.

The substitution t = -log x (x = exp (-t), t + 1 = 1 - log x, dt = -dx / x)
carries the half line (0, infinity) onto the unit interval (0, 1) and gives the
equivalent form

  gamma_E = integral over (0, 1) of 1 / (1 - log x) dx.

The reduction isolates the purely analytic half of the problem (H1: the change
of variables identity, a true statement about Lebesgue integrals) from the
arithmetic core (H2: irrationality of the shifted integral), which is the open
part of the problem.
-/

namespace OMA.R_arxiv_2210_06768_R1

open OMA.S_arxiv_2210_06768

/-- H1: the substitution t = -log x identifies the two integral representations.
This is a genuine analytic identity (integrability on both sides plus the
change of variables formula), not a restatement of irrationality. -/
def H1 : Prop :=
  eulerGompertz = ∫ x in Set.Ioo (0 : ℝ) 1, 1 / (1 - Real.log x)

/-- H2: the remaining arithmetic core, namely irrationality of the value of the
shifted integral. -/
def H2 : Prop :=
  Irrational (∫ x in Set.Ioo (0 : ℝ) 1, 1 / (1 - Real.log x))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_06768.main := by
  intro h1 h2
  rw [h1]
  exact h2

end OMA.R_arxiv_2210_06768_R1
