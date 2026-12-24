import Mathlib

/-!
# First higher term of the Chern character of a Schubert structure sheaf

Source: https://mathoverflow.net/questions/195233

For a partition λ in the k × (n − k) rectangle, the question asks for the
Schubert cycle expansion of ch(𝒪_{X_λ}), especially its component of
codimension |λ| + 1. With zero-based rows, that component is
`-∑ (λ_i + i)/2 · [X_{λ+□_i}]`, summed over addable boxes in the rectangle.

We use the symmetric-function presentation of Grassmannian Schubert calculus
(see https://doi.org/10.1007/JHEP02(2022)044, Appendix A.1,
and https://arxiv.org/abs/1504.02828, Section 3.7).
The universal formula for the whole character is the Grothendieck
bialternant at y_j = 1 − exp(−x_j), with x_j the Chern roots of the dual
tautological bundle. The Chow class of the Schur polynomial of shape μ is
[X_μ] in the rectangle and zero outside it.

To read the first two terms, replace x by t x and cancel the common
Vandermonde degree and the remaining factor t^|λ|. Work modulo t² after
this cancellation. The factored value of y_j/t is x_j − t x_j²/2,
and that of 1 − y_j is 1 − t x_j. The bialternant denominator is also
the β = −1 numerator for the empty shape. Both determinants below have
their columns multiplied by the same unit 1 + t (k − 1) x_j/2.
This cancels in their ratio.

The Chow target is modeled additively by taking the quotient by the span
of the Schur polynomials outside the rectangle. We use the rational function
field as an ambient vector space for bialternants. Its subspace spanned by
the Schur polynomials maps to the quotient with exactly the stated Schur
relations. The empty partition and k = 0 use the same formula.
-/

namespace OMA.S_mo_195233

open scoped BigOperators Classical

abbrev Roots (k : ℕ) := FractionRing (MvPolynomial (Fin k) ℚ)

abbrev Jet (k : ℕ) := TrivSqZeroExt (Roots k) (Roots k)

noncomputable def root {k : ℕ} (j : Fin k) : Roots k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (Roots k) (MvPolynomial.X j)

def rowPower {k : ℕ} (shape : Fin k → ℕ) (i : Fin k) : ℕ :=
  shape i + (k - 1 - i.val)

def addBox {k : ℕ} (shape : Fin k → ℕ) (r : Fin k) : Fin k → ℕ :=
  fun i => shape i + if i = r then 1 else 0

noncomputable def alternant {k : ℕ} (shape : Fin k → ℕ) : Roots k :=
  (Matrix.of fun i j => root j ^ rowPower shape i).det

noncomputable def schur {k : ℕ} (shape : Fin k → ℕ) : Roots k :=
  alternant shape / alternant (fun _ => 0)

def jetPair {k : ℕ} (a b : Roots k) : Jet k :=
  ⟨a, b⟩

noncomputable def grothJet {k : ℕ} (shape : Fin k → ℕ) : Jet k :=
  (Matrix.of (fun i j : Fin k =>
    let x := root j
    jetPair (k := k) x (-x ^ 2 / 2) ^ rowPower shape i *
      jetPair (k := k) 1 (-x) ^ i.val *
      jetPair (k := k) 1 (((k - 1 : ℕ) : Roots k) * x / 2)) :
        Matrix (Fin k) (Fin k) (Jet k)).det

noncomputable def chernJet {k : ℕ} (shape : Fin k → ℕ) : Jet k :=
  grothJet shape * (grothJet (fun _ => 0))⁻¹

def boxWeight {k : ℕ} (shape : Fin k → ℕ) (i : Fin k) : ℚ :=
  -((shape i : ℚ) + (i.val : ℚ)) / 2

def Fits {k : ℕ} (n : ℕ) (shape : Fin k → ℕ) : Prop :=
  ∀ i, shape i ≤ n - k

noncomputable def outsideRectangle (k n : ℕ) : Submodule ℚ (Roots k) :=
  Submodule.span ℚ (schur '' {shape : Fin k → ℕ | Antitone shape ∧ ¬ Fits n shape})

noncomputable def cycle {k : ℕ} (n : ℕ) (shape : Fin k → ℕ) :
    Roots k ⧸ outsideRectangle k n :=
  (outsideRectangle k n).mkQ (schur shape)

/-- The degree-|shape| cycle and the degree-(|shape|+1) correction in Schubert cycles. -/
theorem main : ∀ (k n : ℕ), k ≤ n → ∀ (shape : Fin k → ℕ),
    Antitone shape → Fits n shape →
    (outsideRectangle k n).mkQ (chernJet shape).fst = cycle n shape ∧
    (outsideRectangle k n).mkQ (chernJet shape).snd =
      ∑ i ∈ Finset.univ.filter (fun i => Antitone (addBox shape i) ∧ Fits n (addBox shape i)),
        boxWeight shape i • cycle n (addBox shape i) := by
  sorry

end OMA.S_mo_195233
