import Mathlib

/-!
# Can one compute generators of a polynomial ideal's radical in general?

Source: https://mathoverflow.net/questions/161135
Alex Flint, MathOverflow, CC BY-SA 3.0. The author asks for a general
method without first computing a Gröbner basis of the input ideal.

The source specifies neither a ground field nor extra field algorithms.
We take the general field-arithmetic interpretation. Coefficients have
distinct names, with equality and the field operations available. A
presentation e assigns a field value to every name. We reuse the carrier
K as the set of names, allowing any bijective labelling. A polynomial is
a finite list of coefficient names and exponent vectors.

A terminating computation makes finitely many observations. Include
both arguments and returned names of all queries in S. Agreement on
the addition and multiplication tables on S, including 0 and 1, then
preserves the transcript, also for subtraction and division. The output
must be the same list of names. The list and the observations may depend
on the input and the presentation.

We state a necessary condition, allowing even a different procedure for
each field and number of variables. There is no complexity or intermediate
computation restriction, so a negative answer excludes in particular any
method avoiding an initial Gröbner basis. This interpretation leaves open
special fields and richer interfaces, such as a factorization oracle.
-/

namespace OMA.S_mo_161135

abbrev Code (K : Type) (d : ℕ) := List (K × (Fin d →₀ ℕ))

/-- Interpret the coefficient names in a sparse polynomial. -/
noncomputable def decode {K : Type} [Field K] {d : ℕ} (e : Equiv.Perm K)
    (p : Code K d) : MvPolynomial (Fin d) K :=
  (p.map fun t => MvPolynomial.monomial t.2 (e t.1)).sum

noncomputable def generated {K : Type} [Field K] {d : ℕ} (e : Equiv.Perm K)
    (L : List (Code K d)) : Ideal (MvPolynomial (Fin d) K) :=
  Ideal.span (decode e '' {p | p ∈ L})

/-- The finite diagram visible on a set of names. -/
def Agree {K : Type} [Field K] (e f : Equiv.Perm K) (S : Finset K) : Prop :=
  (∀ x ∈ S, (e x = 0 ↔ f x = 0) ∧ (e x = 1 ↔ f x = 1)) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    (e x + e y = e z ↔ f x + f y = f z) ∧ (e x * e y = e z ↔ f x * f y = f z)

/-- The finite observation requirement for a uniform radical procedure. -/
theorem main :
    ∀ (K : Type) [Field K] (d : ℕ),
      ∃ A : Equiv.Perm K → List (Code K d) → List (Code K d),
        (∀ e L, ∃ S : Finset K, ∀ f, Agree e f S → A e L = A f L) ∧
        ∀ e L, generated e (A e L) = (generated e L).radical := by
  sorry

end OMA.S_mo_161135
