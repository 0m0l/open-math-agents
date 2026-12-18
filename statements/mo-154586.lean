import Mathlib

/-!
# A reduced equidimensional germ whose tangent cone has an embedded component

Source: https://mathoverflow.net/questions/154586

Question (in my words): can a reduced, equidimensional germ of a complex singularity have a
tangent cone with embedded components but without multiple (non-reduced) irreducible
components? If so, how can one build an example?

Answer formalized here: yes. Work in `ℂ[x, y, z, w]` with `x = X 0`, `y = X 1`, `z = X 2`,
`w = X 3`. The germ at the origin is the union of the plane `x = y = 0` and the smooth
surface `x = w ^ 2, z = 0`. Its tangent cone at the origin is the union of the planes
`x = y = 0` and `x = z = 0`, both with multiplicity one, with an embedded component
supported on the line `x = y = z = 0`.

Encoding choices.
* The tangent cone at the origin of an ideal `I` is the ideal spanned by the initial forms
  (lowest-degree homogeneous components) of the elements of `I`, as defined below.
* Reduced and equidimensional: `I = P1 ⊓ P2` with `P1`, `P2` prime and incomparable (so `I`
  is radical with exactly the two minimal primes `P1`, `P2`), each of dimension two.
  Both components pass through the origin.
* Embedded component without multiple components: the tangent cone is `Q1 ⊓ Q2 ⊓ Q3` with
  `Q1`, `Q2` incomparable primes, `Q3` primary with `Q1` and `Q2` inside its radical, and the
  tangent cone is not `Q1 ⊓ Q2`. So the minimal primes of the tangent cone are `Q1`, `Q2`,
  its localization at each of them is the prime itself (multiplicity one), and the primary
  component `Q3` is embedded and cannot be removed.
* The example is algebraic; its germ at the origin is the analytic germ in question (both
  components are smooth surfaces through the origin), and the tangent cone of the analytic
  germ is computed from the same initial forms.

Status on MathOverflow: answered; the example `⟨x, y⟩ ∩ ⟨z, w ^ 2 - x⟩` with tangent cone
`⟨x z, y z, x ^ 2, x y⟩` is given in the answer there. This file states the full claim.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_154586

open MvPolynomial

/-- The polynomial ring `ℂ[x, y, z, w]`. -/
abbrev R := MvPolynomial (Fin 4) ℂ

/-- Initial forms of the elements of `I`: the lowest-degree homogeneous component of each
element (all components of lower degree vanish). -/
def initialForms (I : Ideal R) : Set R :=
  {g | ∃ f ∈ I, ∃ n : ℕ, (∀ m < n, homogeneousComponent m f = 0) ∧
    g = homogeneousComponent n f}

/-- The ideal of the tangent cone at the origin. -/
noncomputable def tangentCone (I : Ideal R) : Ideal R := Ideal.span (initialForms I)

theorem main : ∃ I P1 P2 Q1 Q2 Q3 : Ideal R,
    I = P1 ⊓ P2 ∧ P1.IsPrime ∧ P2.IsPrime ∧ ¬ P1 ≤ P2 ∧ ¬ P2 ≤ P1 ∧
    ringKrullDim (R ⧸ P1) = 2 ∧ ringKrullDim (R ⧸ P2) = 2 ∧
    I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 4 → ℂ)) ∧
    tangentCone I = Q1 ⊓ Q2 ⊓ Q3 ∧ tangentCone I ≠ Q1 ⊓ Q2 ∧
    Q1.IsPrime ∧ Q2.IsPrime ∧ ¬ Q1 ≤ Q2 ∧ ¬ Q2 ≤ Q1 ∧
    Q3.IsPrimary ∧ Q1 ≤ Q3.radical ∧ Q2 ≤ Q3.radical := by sorry

end OMA.S_mo_154586
