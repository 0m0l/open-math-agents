import Mathlib

/-! # How to assess the influence of a specific term in this telescoping series for ζ(s)?
https://mathoverflow.net/questions/199986

Perturb just the middle numerator. Given the displayed sum representation, the
original numerator is the unique choice for which the grouped series has a sum,
not only when ζ vanishes or when the numerator has vanishing real part.
-/
namespace OMA.S_mo_199986

noncomputable def term (s a : ℂ) (k : ℕ) : ℂ :=
  let n : ℂ := (k : ℂ) + 1
  n / (n + 1) ^ s - a / n ^ s - (n - 1) / (n - 1) ^ s

theorem main : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    HasSum (term s (1 - 2*s)) (2*(s-1)*riemannZeta s) →
    ∀ a : ℂ, Summable (term s a) ↔ a = 1 - 2*s := by sorry

end OMA.S_mo_199986
