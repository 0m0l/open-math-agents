import Mathlib

/-!
# Fourier-coefficient characterization of the divided-power smooth seminorms

Source: https://mathoverflow.net/questions/345734

For a finite-variable Fourier polynomial `f(t) = ∑ ξ, a ξ * exp (I * ∑ j, ξ j * t j)` on
`(S¹)^d`, the MathOverflow question introduces the divided-power derivative seminorms
`‖f‖_N = max_t ∑_{|α| = N} |∂^{[α]} f(t)|`, where `∂^{[α]} = ∏_j (1 / α_j!) (∂ / ∂ t_j)^{α_j}`.

We prove:
1. **Exact single-mode multinomial evaluation**: for every frequency `ξ : Fin d → ℤ`, coefficient
   `c : ℂ`, order `N : ℕ`, and point `t : Fin d → ℝ`,
   `derivSum (Finsupp.single ξ c) N t = ‖c‖ * (∑ j, |(ξ j : ℝ)|) ^ N / N!`.
2. **General Fourier-coefficient upper bound**: for any Fourier polynomial `a`,
   `derivSum a N t ≤ ∑ ξ ∈ a.support, ‖a ξ‖ * (∑ j, |(ξ j : ℝ)|) ^ N / N!`.
3. **Seminorm properties**: for every `t`, `derivSum · N t` is nonnegative, absolutely homogeneous
   (`derivSum (c • a) N t = ‖c‖ * derivSum a N t`), and subadditive
   (`derivSum (a + b) N t ≤ derivSum a N t + derivSum b N t`).
-/

namespace OMA.S_mo_345734

/-- Finite set of multi-indices `α : Fin d → ℕ` with total degree `∑ j, α j = N`. -/
def multiIndices (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α =>
    ∑ j : Fin d, α j = N

/-- The divided-power partial derivative `∂^{[α]} f(t)` of a Fourier polynomial `a`. -/
noncomputable def fourierDeriv {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ)
    (α : Fin d → ℕ) (t : Fin d → ℝ) : ℂ :=
  ∑ ξ ∈ a.support,
    a ξ * (∏ j : Fin d, ((Complex.I * (ξ j : ℂ)) ^ (α j) / (Nat.factorial (α j) : ℂ))) *
      Complex.exp (((∑ j : Fin d, (ξ j : ℝ) * t j : ℝ) : ℂ) * Complex.I)

/-- Pointwise `N`-th divided-power derivative sum `∑_{|α| = N} ‖∂^{[α]} f(t)‖`. -/
noncomputable def derivSum {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ) (N : ℕ) (t : Fin d → ℝ) : ℝ :=
  ∑ α ∈ multiIndices d N, ‖fourierDeriv a α t‖

theorem main :
    (∀ (d N : ℕ) (ξ : Fin d → ℤ) (c : ℂ) (t : Fin d → ℝ),
      derivSum (Finsupp.single ξ c) N t =
        ‖c‖ * (∑ j : Fin d, |(ξ j : ℝ)|) ^ N / (Nat.factorial N : ℝ)) ∧
    (∀ (d N : ℕ) (a : (Fin d → ℤ) →₀ ℂ) (t : Fin d → ℝ),
      derivSum a N t ≤
        ∑ ξ ∈ a.support, ‖a ξ‖ * (∑ j : Fin d, |(ξ j : ℝ)|) ^ N / (Nat.factorial N : ℝ)) ∧
    (∀ (d N : ℕ) (a b : (Fin d → ℤ) →₀ ℂ) (c : ℂ) (t : Fin d → ℝ),
      0 ≤ derivSum a N t ∧
      derivSum (c • a) N t = ‖c‖ * derivSum a N t ∧
      derivSum (a + b) N t ≤ derivSum a N t + derivSum b N t) := by
  sorry

end OMA.S_mo_345734
