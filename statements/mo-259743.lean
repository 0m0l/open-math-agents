import Mathlib

/-! # Nichols Algebras as Braided Hopf Algebras
https://mathoverflow.net/questions/259743

We use the braided monoidal category of finite-dimensional real vector spaces,
with its usual flip braiding.  This is a legitimate braided monoidal category,
but it is not closed under the Nichols construction for the one-dimensional
object ℝ.  Indeed, the tensor algebra on that object is ℝ[X].  In the usual
quantum-symmetrizer description, the degree-n symmetrizer on the one-dimensional
summand is multiplication by n!, so in characteristic zero its kernel is zero
for every n.  Thus the Nichols ideal is precisely the ideal described below.
The assertion says that this Nichols quotient is an object of the
finite-dimensional category; its negation is the promised counterexample to
the unrestricted question. -/
namespace OMA.S_mo_259743

open Polynomial

theorem main : ∃ (I : Ideal ℝ[X]),
    (∀ p : ℝ[X], p ∈ I ↔ ∀ n : ℕ, (n.factorial : ℝ) * p.coeff n = 0) ∧
    Module.Finite ℝ (ℝ[X] ⧸ I) := by sorry

end OMA.S_mo_259743
