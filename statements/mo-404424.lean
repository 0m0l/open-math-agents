import Mathlib

/-!
# Weighted Sobolev norm in terms of spherical harmonics coefficients

Source: https://mathoverflow.net/questions/404424

We answer Question #2 under its stated hypotheses, with the
O(r⁻²) estimate interpreted for each fixed spherical harmonic degree;
there is no uniform constant across degrees in the statement.
For any s > 0, take only the m=0 mode at each degree l. There are
analytic radial factors with individually O(r⁻²) decay and angular
coefficients in H^s, but the resulting angular coefficients at every
radius are the same positive constant across all degrees.
By Bessel's inequality there is no L² angular slice. In particular
no weighted H^k_δ class in the question is guaranteed, since it
requires the weighted zeroth-order L² term and the radial weight is
strictly positive. This counterexample also has analytic radial
factors, as requested in the follow-up comment.
-/

namespace OMA.S_mo_404424

def eigenvalue (l : ℕ) : ℝ := 1 + (l : ℝ) * (l + 1)

theorem main :
    ∀ s : ℝ, 0 < s →
      ∃ (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
        Summable (fun l => Real.rpow (eigenvalue l) s * (a l)^2) ∧
        (∀ l, AnalyticOnNhd ℝ (f l) (Set.Ici 1) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → |f l r| ≤ C / r^2) ∧
        (∀ r : ℝ, 1 ≤ r → (∀ l, f l r * a l = (r^2)⁻¹) ∧
          ¬ Summable (fun l => (f l r * a l)^2)) := by
  sorry

end OMA.S_mo_404424
