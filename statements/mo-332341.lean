import Mathlib
/-! # Spectrum of a Hamiltonian which is a perturbation of Laplacian
https://mathoverflow.net/questions/332341

The displayed differential expression is interpreted on Schwartz functions and
then in Fourier variables.  Constant real coefficients give the real symbol
`B + ∑ (-(ξ j)^2 - A j * ξ j)`, hence the corresponding maximal multiplier
is self-adjoint.  The theorem records a genuine counterexample to the proposed
``large coefficients force a positive discrete eigenvalue'' assertion.
-/
namespace OMA.S_mo_332341
open MeasureTheory
open scoped ContDiff ComplexConjugate
abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def symbol (A : Fin 3 → ℝ) (B : ℝ) (x : Space) : ℝ :=
  B + ∑ j, (-(x j)^2 - A j * x j)

theorem main : ∀ R : ℝ, 0 ≤ R → ∃ (A : Fin 3 → ℝ) (B : ℝ),
    (∀ j, ContDiff ℝ ∞ (fun _ : Space => A j)) ∧
    ContDiff ℝ ∞ (fun _ : Space => B) ∧
    (∀ x, conj (symbol A B x : ℂ) = symbol A B x) ∧
    (∀ j, R < |A j|) ∧ R < |B| ∧ ¬ ∃ (e : ℝ) (f : Space → ℂ),
      0 < e ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∀ᵐ x ∂volume, (symbol A B x : ℂ) * f x = (e : ℂ) * f x := by sorry
end OMA.S_mo_332341
