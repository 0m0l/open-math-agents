import Mathlib

/-!
# Karlin-Rubin: the cut-off constant under a non-strictly monotone likelihood ratio
Source: https://mathoverflow.net/questions/259598

The asker notes that the usual proof of the Karlin-Rubin theorem says: there is `k₁` such that
`T x ≥ k` implies `f(x|θ₂)/f(x|θ₁) ≥ k₁` and `T x < k` implies `f(x|θ₂)/f(x|θ₁) < k₁`, and asks
whether this is true for every family with (non-strictly) monotone likelihood ratio in `T`, and
what happens for the uniform distribution `U(0,θ)` with `T` the sample maximum.

Claim below (densities are functions into `ENNReal`, so `c/0 = ∞` for `c > 0` as in the question;
the likelihood ratio is only considered on the set where at least one density is positive):

* (A) If the likelihood ratio is monotone in `T`, then for every `k` there is `k₁` with
  ratio `≥ k₁` when `T ≥ k` and ratio `≤ k₁` when `T < k` (weak inequality on the second side).
* (B) For the uniform family `U(0,θ)` with a sample of size `n+1` (density w.r.t. Lebesgue measure on
  `ℝ^(n+1)`) and `T` the sample maximum, the likelihood ratio of `θ₂ > θ₁` is monotone in `T`, yet for
  every cut-off `0 < k < θ₁` there is NO `k₁` with the strict version of the assertion.
So the assertion with the strict inequality is false in general, and false for the uniform
distribution; the weak-inequality version is the correct one.
-/

namespace OMA.S_mo_259598

/-- Density of the uniform distribution on `(0,θ)^(n+1)` (a sample of size `n+1`). -/
noncomputable def unifDensity (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) : ENNReal :=
  if ∀ i, 0 < x i ∧ x i < θ then ((ENNReal.ofReal θ)⁻¹) ^ (n + 1) else 0

/-- The sample maximum. -/
noncomputable def maxStat (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem main :
    (∀ (X : Type) (f₁ f₂ : X → ENNReal) (T : X → ℝ),
      (∀ x y, (0 < f₂ x ∨ 0 < f₁ x) → (0 < f₂ y ∨ 0 < f₁ y) → T x ≤ T y →
        f₂ x / f₁ x ≤ f₂ y / f₁ y) →
      ∀ k : ℝ, ∃ k₁ : ENNReal, ∀ x, (0 < f₂ x ∨ 0 < f₁ x) →
        (k ≤ T x → k₁ ≤ f₂ x / f₁ x) ∧ (T x < k → f₂ x / f₁ x ≤ k₁)) ∧
    (∀ (n : ℕ) (θ₁ θ₂ : ℝ), 0 < θ₁ → θ₁ < θ₂ →
      (∀ x y : Fin (n + 1) → ℝ,
        (0 < unifDensity n θ₂ x ∨ 0 < unifDensity n θ₁ x) →
        (0 < unifDensity n θ₂ y ∨ 0 < unifDensity n θ₁ y) →
        maxStat n x ≤ maxStat n y →
        unifDensity n θ₂ x / unifDensity n θ₁ x ≤ unifDensity n θ₂ y / unifDensity n θ₁ y) ∧
      (∀ k : ℝ, 0 < k → k < θ₁ →
        ¬ ∃ k₁ : ENNReal, ∀ x : Fin (n + 1) → ℝ,
          (0 < unifDensity n θ₂ x ∨ 0 < unifDensity n θ₁ x) →
          (k ≤ maxStat n x → k₁ ≤ unifDensity n θ₂ x / unifDensity n θ₁ x) ∧
          (maxStat n x < k → unifDensity n θ₂ x / unifDensity n θ₁ x < k₁))) := by
  sorry

end OMA.S_mo_259598
