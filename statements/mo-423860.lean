import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rank of the matroid of monomials in three binary linear forms

Source: https://mathoverflow.net/questions/423860
Credit: @AlexxRussell

For each subset of exponent triples of degree `d`, match its elements with a
second copy of itself. Decorate an edge from `v` to `u` by choosing `d - (u.a + v.b)`
objects from a set of size `u.c + v.c`, with no choices when `u.a + v.b > d`.
The rank is the largest subset for which the even and odd decorated matching
counts differ.
-/

open scoped BigOperators

namespace Mo423860

structure Exponents (d : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  total : a + b + c = d
  deriving DecidableEq

/-- The element of Jake Levinson's matroid indexed by an exponent triple. -/
noncomputable def binary {d : ℕ} (u : Exponents d) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ u.a * MvPolynomial.X 1 ^ u.b *
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ u.c

/-- Number of choices of an edge decoration. -/
def decorationCount {d : ℕ} (u v : Exponents d) : ℕ :=
  if u.a + v.b ≤ d then (u.c + v.c).choose (d - (u.a + v.b)) else 0

/-- Number of even decorated matchings minus number of odd decorated matchings. -/
noncomputable def matchingBalance {d : ℕ} (t : Finset (Exponents d)) : ℤ :=
  ∑ σ : Equiv.Perm t, (Equiv.Perm.sign σ : ℤ) *
    ∏ j : t, (decorationCount (σ j).val j.val : ℤ)

end Mo423860

namespace OMA.S_mo_423860

open Mo423860

/-- A binomial matching formula for the rank of every restriction of the matroid. -/
theorem main : ∀ (d : ℕ) (s : Finset (Exponents d)),
    Module.finrank ℂ (Submodule.span ℂ (binary '' (s : Set (Exponents d)))) =
      s.powerset.sup (fun t => if matchingBalance t = 0 then 0 else t.card) := by
  sorry

end OMA.S_mo_423860
