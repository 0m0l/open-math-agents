import Mathlib

/-!
# Convergence, symmetry, periodicity, and shift equations of the elliptic Gamma function (MathOverflow 354918)

Source: https://mathoverflow.net/questions/354918 (question body, opening definition:
"$\Gamma(z,\tau,\sigma)=\prod_{j,k=0}^\infty\frac{1-e^{2\pi i((j+1)\tau+(k+1)\sigma-z)}}{1-e^{2\pi i(j\tau+k\sigma+z)}}$
with $z,\tau,\sigma\in\mathbb{C}$ and $\mathrm{Im}\,\tau,\mathrm{Im}\,\sigma>0$").

Conventions mapped to Mathlib:
- Writing `p = exp(2πi τ)`, `q = exp(2πi σ)`, `u = exp(2πi z)`, the double product is
  `ellGamma z τ σ := ∏' jk : ℕ × ℕ, (1 - exp(2πi((jk.1+1)τ + (jk.2+1)σ - z))) / (1 - exp(2πi(jk.1 τ + jk.2 σ + z)))`.
- The Jacobi theta function (mentioned in the same paragraph as an automorphic form of degree `0`) is
  `theta0 z σ := ∏' k : ℕ, (1 - exp(2πi(k σ + z))) * (1 - exp(2πi((k+1) σ - z)))`.
- Assuming `0 < τ.im`, `0 < σ.im`, and no poles (`∀ j k : ℕ, exp(2πi(j τ + k σ + z)) ≠ 1`), we assert:
  1. The double product defining `Γ(z, τ, σ)` is `Multipliable`.
  2. Symmetry: `Γ(z, τ, σ) = Γ(z, σ, τ)`.
  3. Periodicity: `Γ(z + 1, τ, σ) = Γ(z, τ, σ)`.
  4. Difference equation: `Γ(z + τ, τ, σ) = θ_0(z, σ) * Γ(z, τ, σ)` (and symmetrically
     `Γ(z + σ, τ, σ) = θ_0(z, τ) * Γ(z, τ, σ)`).

(Note: the source has a minor typo writing `Im τ, Im τ > 0` for `Im τ, Im σ > 0`.)

What is not formalized: the `SL(3, ℤ)` modular transformation equation involving the
polynomial `Q(z; τ, σ)` (since `Q` is not specified in the question) or the notion of degree
of an automorphic form asked in the question.

Credit: @yhay81
-/

namespace OMA.S_mo_354918

theorem main :
    ∀ (z τ σ : ℂ), 0 < τ.im → 0 < σ.im →
      (∀ j k : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * τ + (k : ℂ) * σ + z)) ≠ 1) →
      let e : ℂ → ℂ := fun w ↦ Complex.exp (2 * Real.pi * Complex.I * w)
      let ellGamma : ℂ → ℂ → ℂ → ℂ := fun z' τ' σ' ↦
        ∏' jk : ℕ × ℕ,
          (1 - e (((jk.1 + 1 : ℕ) : ℂ) * τ' + ((jk.2 + 1 : ℕ) : ℂ) * σ' - z')) /
          (1 - e ((jk.1 : ℂ) * τ' + (jk.2 : ℂ) * σ' + z'))
      let theta0 : ℂ → ℂ → ℂ := fun z' σ' ↦
        ∏' k : ℕ, (1 - e ((k : ℂ) * σ' + z')) * (1 - e (((k + 1 : ℕ) : ℂ) * σ' - z'))
      Multipliable (fun jk : ℕ × ℕ ↦
        (1 - e (((jk.1 + 1 : ℕ) : ℂ) * τ + ((jk.2 + 1 : ℕ) : ℂ) * σ - z)) /
        (1 - e ((jk.1 : ℂ) * τ + (jk.2 : ℂ) * σ + z))) ∧
      ellGamma z τ σ = ellGamma z σ τ ∧
      ellGamma (z + 1) τ σ = ellGamma z τ σ ∧
      ellGamma (z + τ) τ σ = theta0 z σ * ellGamma z τ σ ∧
      ellGamma (z + σ) τ σ = theta0 z τ * ellGamma z τ σ := by
  sorry

end OMA.S_mo_354918
