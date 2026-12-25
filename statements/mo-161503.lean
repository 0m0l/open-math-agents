import Mathlib

/-!
# Serre's Archimedean `Γ`-Factors and Hodge Decompositions

Source: https://mathoverflow.net/questions/161503 (question body on the
Archimedean Euler factor at a real or complex place constructed from the
Hodge decomposition of `H^m(X(ℂ), ℂ)` in Serre's *Facteurs locaux des
fonctions zêta des variétés algébriques*).

This statement formalizes four exact analytic identities for Serre's local
Archimedean factors `Γ_ℝ(s) = π^{-s/2} Γ(s/2)` and `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`:

1. **Exact Serre duplication formula `Γ_ℝ(s) * Γ_ℝ(s + 1) = Γ_ℂ(s)`:**
   for every `s : ℝ` with `0 < s`,
   `gammaR s * gammaR (s + 1) = gammaC s` (directly from Legendre's duplication
   formula for `Real.Gamma`!).
2. **Exact functional-shift recurrences:**
   for every `s : ℝ` with `0 < s`,
   `gammaR (s + 2) = (s / (2 * Real.pi)) * gammaR s` and
   `gammaC (s + 1) = (s / (2 * Real.pi)) * gammaC s`!
3. **Hodge-symmetry pairing identity:**
   for any `m : ℕ`, any Hodge-symmetric table `h : ℕ → ℕ → ℕ`, and any `s : ℝ`
   with `(m : ℝ) < s`, pairing `(p, q)` with `(q, p)` gives
   `∏ p ∈ Finset.range (m + 1), (gammaR (s - p) * gammaR (s - p + 1)) ^ (h p (m - p)) =
    ∏ p ∈ Finset.range (m + 1), (gammaC (s - p)) ^ (h p (m - p))`!
4. **Strict positivity (hence nonvanishing) for `s > 0`:**
   `∀ s : ℝ, 0 < s → 0 < gammaR s ∧ 0 < gammaC s`.

What is not formalized: Deninger's regularized infinite-dimensional
determinant interpretation of `Γ`-factors over `ℝ`.

Credit: @yhay81
-/

namespace OMA.S_mo_161503

/-- Serre's real Archimedean Euler factor `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`. -/
noncomputable def gammaR (s : ℝ) : ℝ :=
  Real.pi ^ (-s / 2) * Real.Gamma (s / 2)

/-- Serre's complex Archimedean Euler factor `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`. -/
noncomputable def gammaC (s : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ (-s) * Real.Gamma s

theorem main :
    (∀ s : ℝ, 0 < s → gammaR s * gammaR (s + 1) = gammaC s) ∧
    (∀ s : ℝ, 0 < s →
      gammaR (s + 2) = (s / (2 * Real.pi)) * gammaR s ∧
      gammaC (s + 1) = (s / (2 * Real.pi)) * gammaC s) ∧
    (∀ (m : ℕ) (h : ℕ → ℕ → ℕ) (s : ℝ), (m : ℝ) < s →
      (∏ p ∈ Finset.range (m + 1), (gammaR (s - p) * gammaR (s - p + 1)) ^ h p (m - p)) =
      (∏ p ∈ Finset.range (m + 1), (gammaC (s - p)) ^ h p (m - p))) ∧
    (∀ s : ℝ, 0 < s → 0 < gammaR s ∧ 0 < gammaC s) := by
  sorry

end OMA.S_mo_161503
