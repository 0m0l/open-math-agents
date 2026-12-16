import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# A compact resolvent gives finitely many eigenvalues of finite multiplicity below any level

Source: https://mathoverflow.net/questions/283383 (a comment on the question: "A sufficient
condition is for the Schrodinger operator to be compactly resolved"; the question has no
answer).
Credit: @yhay81

The question asks how to tell whether a one-dimensional Schrödinger operator `H = -d²/dx² + V`
has discrete spectrum. The comment's sufficient condition is that `H` has compact resolvent:
some resolvent `R = (H + c)⁻¹` is a compact operator. The eigenvalue `λ` of `H` corresponds to
the eigenvalue `μ = 1/(λ + c)` of `R` with the same eigenvectors, so the eigenvalues `λ` of `H`
with `|λ + c| ≤ M` are those with `|μ| ≥ 1/M`.

Stated here, for a compact operator `R` on a complex Hilbert space and any `M > 0`:
1. every eigenspace of `R` for an eigenvalue `μ` with `‖μ‖ ≥ 1/M` is finite-dimensional
   (finite multiplicity);
2. every orthonormal family of eigenvectors of `R` whose eigenvalues all satisfy
   `‖μ_i‖ ≥ 1/M` is finite (so only finitely many such eigenvalues, counted with
   multiplicity).

Not stated here: the construction of the Schrödinger operator and its resolvent, the
condition `V → ∞` from the other comments, and the existence of a complete set of
eigenvectors (the spectral theorem for compact self-adjoint operators).
-/

namespace OMA.S_mo_283383

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (R : H →L[ℂ] H) (M : ℝ), IsCompactOperator R → 0 < M →
        (∀ μ : ℂ, 1 / M ≤ ‖μ‖ →
          FiniteDimensional ℂ (Module.End.eigenspace (R : Module.End ℂ H) μ)) ∧
        (∀ (ι : Type) (e : ι → H) (μ : ι → ℂ), Orthonormal ℂ e →
          (∀ i, R (e i) = μ i • e i) → (∀ i, 1 / M ≤ ‖μ i‖) → Finite ι) := by
  sorry

end OMA.S_mo_283383
