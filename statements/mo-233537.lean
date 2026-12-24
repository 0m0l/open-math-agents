import Mathlib

/-!
# Solving the sextic with univariate meromorphic functions

Source: https://mathoverflow.net/questions/233537
John Jiang, MathOverflow, CC BY-SA 3.0.

We address the first question with meromorphic in its usual
single-valued sense on the complex plane. We prove a stronger
obstruction for every degree at least two, hence in particular six.
Keep all coefficients except the constant fixed. Even countably
many candidate formulas together can select a root at only countably
many settings of the constant. Thus a choice of formula depending
on the input does not help for any fixed countable list.

A formula may use arbitrary fixed complex constants and arbitrary
single-valued univariate meromorphic functions. We even allow values
at poles, and use totalized division. A finite library with a fixed
finite or countable stock of constants gives at most countably many
finite expressions. We do not address multivalued functions, local
inverse germs with branch choices, or the general resolvent degree
problem.
-/

namespace OMA.S_mo_233537

open Polynomial

inductive Formula : (Polynomial ℂ → ℂ) → Prop
  | coeff (i : ℕ) : Formula (fun p => p.coeff i)
  | const (z : ℂ) : Formula (fun _ => z)
  | add {f g} : Formula f → Formula g → Formula (fun p => f p + g p)
  | mul {f g} : Formula f → Formula g → Formula (fun p => f p * g p)
  | inv {f} : Formula f → Formula (fun p => (f p)⁻¹)
  | apply {f} (g : ℂ → ℂ) : Meromorphic g → Formula f → Formula (fun p => g (f p))

/-- The right sides w of p(X) = w solved by the given list form a countable set. -/
theorem main : ∀ p : Polynomial ℂ, 2 ≤ p.natDegree →
    ∀ f : ℕ → Polynomial ℂ → ℂ, (∀ i, Formula (f i)) →
      Set.Countable {w : ℂ | ∃ i, (p - C w).IsRoot (f i (p - C w))} := by
  sorry

end OMA.S_mo_233537
