import Mathlib

/-!
# Hypersurfaces of Arbitrarily High Degree with the Same Rational Points as a Projective Variety

Source: https://mathoverflow.net/questions/393881

The question asks whether a closed immersion `X ↪ Y` of projective varieties over `ℚ`
inducing a surjection `X(ℚ) → Y(ℚ)` forces a relation between the geometric invariants
(such as Hodge numbers or degree) of `X` and `Y`.

As shown in the comments on MO 393881, given any projective algebraic set
`X = V(f₁, ..., fₗ) ⊆ ℙ^n_ℚ` cut out by homogeneous polynomials `f₁, ..., fₗ ∈ ℚ[x₀, ..., xₙ]`
of a common positive degree `D` (not all zero), for every integer `m ≥ 1` the homogeneous
polynomial `F_m = ∑_i f_i^{2m}` is nonzero, homogeneous of degree `2 m D` (arbitrarily large),
and defines a projective hypersurface `V(F_m) ⊆ ℙ^n_ℚ` containing `X` with the exact same
`ℚ`-rational points `V(F_m)(ℚ) = X(ℚ)`.
-/

namespace OMA.S_mo_393881

open MvPolynomial

/-- The homogeneous vanishing locus in `ℚ^{n+1} \ {0}` (representing `ℙ^n(ℚ)`) of a family
of polynomials. -/
def rationalZeroLocus {n l : ℕ} (f : Fin l → MvPolynomial (Fin (n + 1)) ℚ) :
    Set (Fin (n + 1) → ℚ) :=
  { a | a ≠ 0 ∧ ∀ i, MvPolynomial.eval a (f i) = 0 }

theorem main :
    ∀ (n l D : ℕ), 0 < D →
      ∀ (f : Fin l → MvPolynomial (Fin (n + 1)) ℚ),
        (∀ i, (f i).IsHomogeneous D) →
        (∃ i, f i ≠ 0) →
        ∀ m : ℕ, 0 < m →
          ∃ F : MvPolynomial (Fin (n + 1)) ℚ,
            F ≠ 0 ∧
            F.IsHomogeneous (2 * m * D) ∧
            (∀ a : Fin (n + 1) → ℚ,
              (a ≠ 0 ∧ MvPolynomial.eval a F = 0) ↔ a ∈ rationalZeroLocus f) := by
  sorry

end OMA.S_mo_393881
