import Mathlib

/-!
# Smooth polynomial-window approximation of the hinge loss
Source: https://mathoverflow.net/questions/51370
The asker wants a smooth approximation of the hinge loss `h(x) = max 0 (1 - x)` that uses
polynomials and is exact away from the kink: it must coincide with `h` whenever `|x - 1| ≥ ρ`,
where `ρ > 0` can be arbitrarily small.
Claim: for every `ρ > 0` and every smoothness order `k` there is a convex function `f`, of class
`C^k`, equal to `h` outside the window `|x - 1| < ρ`, given by a single polynomial on the closed
window, and sandwiched `h ≤ f ≤ h + ρ`.  (A polynomial window cannot give `C^∞`, so each
finite order `k` is treated.)
-/

namespace OMA.S_mo_51370

theorem main : ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ, ∃ f : ℝ → ℝ,
    ContDiff ℝ k f ∧ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, ρ ≤ |x - 1| → f x = max 0 (1 - x)) ∧
    (∃ p : Polynomial ℝ, ∀ x : ℝ, |x - 1| ≤ ρ → f x = p.eval x) ∧
    (∀ x : ℝ, max 0 (1 - x) ≤ f x ∧ f x ≤ max 0 (1 - x) + ρ) := by
  sorry

end OMA.S_mo_51370
