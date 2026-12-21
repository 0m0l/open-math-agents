import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace OMA.S_mo_500406

open scoped BigOperators

noncomputable def almostCharacter {W H : Type*} [Fintype W]
    (χ : W → ℂ) (R : W → H → ℂ) : H → ℂ :=
  (Fintype.card W : ℂ)⁻¹ • ∑ w, χ w • R w

/-- lafes, https://mathoverflow.net/q/500406, and Jay Taylor's comment.
Apply this to one split Lusztig family, with I indexing its Weyl characters
and J its irreducible unipotent characters. Lusztig's Fourier expansion
(Characters of Reductive Groups over a Finite Field, Theorem 4.23 and
4.24.1) supplies the coefficients, row normalization and orthogonality.
For the special label (1, trivial) the unsigned Fourier pairing with
(x, σ) is dim σ / |C(x)|. Thus its column is nonzero in every row and its
row is nonzero in every column even after the column signs. The distinguished
entry is positive in the split singleton case. Under these Fourier data,
the Weyl almost character is an irreducible unipotent character exactly when
its unipotent family is a singleton. The Fourier expansion is an input. -/
theorem main : ∀ {W H I J : Type*} [Fintype W] [Fintype J]
    (χ : I → W → ℂ) (R : W → H → ℂ) (u : J → H → ℂ)
    (A : I → J → ℝ) (i₀ : I) (j₀ : J),
    LinearIndependent ℝ u →
    (∀ i, almostCharacter (χ i) R = ∑ j, A i j • u j) →
    (∀ i, ∑ j, (A i j) ^ 2 = 1) →
    (∀ i, i ≠ i₀ → ∑ j, A i j * A i₀ j = 0) →
    (∀ i, A i j₀ ≠ 0) →
    (∀ j, A i₀ j ≠ 0) →
    (Subsingleton J → ∀ i, 0 < A i j₀) →
    ∀ i, (∃ j, almostCharacter (χ i) R = u j) ↔ Subsingleton J := by
  sorry

end OMA.S_mo_500406
