import Mathlib

/-!
# Multiplicity of the tensor product of Weyl algebra modules

Source: https://mathoverflow.net/questions/515626 (Jonatan Garcia).
Credit: @deepqntm

The post asks how to obtain Coutinho’s multiplicity bound and points to a stronger
multiplicativity formula. We state that formula at the level of the Hilbert polynomials in
the displayed proof. Over a field of characteristic zero, the Hilbert polynomials of the
filtrations are rational polynomials. Their values agree eventually with the dimensions of
the filtration pieces, given by partial sums of the graded dimensions. The dimension formula
from the proof uses the convolution of the two sequences of graded dimensions for the tensor
product. These numerical hypotheses are the filtered-module data used here.

Degrees are natural degrees of nonzero polynomials. Multiplicity is the leading coefficient
multiplied by the factorial of the degree. We require nonzero Hilbert polynomials so the
degree and multiplicity formulas apply to the nonzero module case in the source.
-/

namespace OMA.S_mo_515626

open Filter

noncomputable def multiplicity (P : Polynomial ℚ) : ℚ :=
  (P.natDegree.factorial : ℚ) * P.leadingCoeff

theorem main :
    ∀ (a b : ℕ → ℕ) (P Q R : Polynomial ℚ),
      P ≠ 0 → Q ≠ 0 → R ≠ 0 →
      (∀ᶠ k : ℕ in atTop, P.eval (k : ℚ) = (∑ i ∈ Finset.range (k + 1), (a i : ℚ))) →
      (∀ᶠ k : ℕ in atTop, Q.eval (k : ℚ) = (∑ j ∈ Finset.range (k + 1), (b j : ℚ))) →
      (∀ᶠ k : ℕ in atTop, R.eval (k : ℚ) =
        ∑ r ∈ Finset.range (k + 1), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
          (a ij.1 : ℚ) * (b ij.2 : ℚ)) →
      R.natDegree = P.natDegree + Q.natDegree ∧
        multiplicity R = multiplicity P * multiplicity Q := by
  sorry

end OMA.S_mo_515626
