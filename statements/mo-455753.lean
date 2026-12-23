import Mathlib

/-!
# A nonnegative second variation does not give a local minimum

Source: https://mathoverflow.net/questions/455753 ("A naive question about the stable solution
and Morse index of elliptic PDE"), question body: for a critical point u of an energy functional
with second variation Q_u, "Q_u(φ) ≥ 0 means local minimum". Two comments on the question
answer that a stable critical point need not be a local minimum (it can even be a local maximum,
e.g. -x^100), and recall the asker's example x^4 - y^4.

Stated here is the asker's belief in its simplest finite-dimensional form, which the comments
refute: every smooth f : ℝ → ℝ with a critical point at 0 (f'(0) = 0) and nonnegative second
variation there (f''(0) h^2 ≥ 0 for all h, i.e. f''(0) ≥ 0) has a local minimum at 0.

Credit: @yhay81

Not stated: the PDE setting (stable solutions of -Δu = f(u), Morse index) and the asker's
remarks on v = -u.
-/

namespace OMA.S_mo_455753

theorem main :
    ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → deriv f 0 = 0 → 0 ≤ deriv (deriv f) 0 → IsLocalMin f 0 := by
  sorry

end OMA.S_mo_455753
