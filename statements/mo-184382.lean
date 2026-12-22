import Mathlib

/-!
# Uniform ellipticity does not give discrete spectrum

Source: https://mathoverflow.net/questions/184382

The asker hopes that for a complete (non-compact) Riemann surface `X` with a Hermitian line
bundle `L`, uniform ellipticity of the Laplace-Beltrami operator `D_L` forces discrete spectrum.
The simplest complete non-compact Riemann surface with a uniformly elliptic Laplacian and the
trivial line bundle is the complex plane `ℂ` with its flat metric, where `D_L = -Δ`.

Claim (answer: no). For every `ε > 0` there is an infinite orthonormal family `f n` of smooth
compactly supported real functions on `ℂ` with `‖Δ (f n)‖₂ ≤ ε` for all `n` (an infinite
orthonormal Weyl sequence at `0`).  Hence `0` lies in the essential spectrum of the Laplacian
on `ℂ` (Weyl's criterion): an operator with discrete spectrum has finite-multiplicity eigenvalues
and no such sequence, so uniform ellipticity does not replace compactness.
-/

namespace OMA.S_mo_184382

open Laplacian MeasureTheory

theorem main : ∀ ε : ℝ, 0 < ε → ∃ f : ℕ → ℂ → ℝ,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n)) ∧
    (∀ n, ∫ z, (f n z) ^ 2 = 1) ∧
    (∀ n m, n ≠ m → ∫ z, f n z * f m z = 0) ∧
    (∀ n, ∫ z, ((Δ (f n)) z) ^ 2 ≤ ε ^ 2) := by
  sorry

end OMA.S_mo_184382
