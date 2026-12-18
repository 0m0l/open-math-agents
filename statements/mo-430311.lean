import Mathlib

/-!
# Universality in the critical strip is preserved by adding a function that tends to zero

Source: https://mathoverflow.net/questions/430311 ("Converse theorem for zeta universality"),
comment (score 7) on the question: "The answer is no for the silly reason that if f(z)
satisfies universality, then so does f(z) + g(z) for any g which tends to zero within the
required strip, like 1/(z^2+1) or e^{iz}."

Universality is taken in Voronin's form, with the arbitrarily large shifts that the positive
lower density in the question provides: f : ℂ → ℂ is universal if for every compact K inside
the strip S = {1/2 < Re s < 1}, every h : ℂ → ℂ continuous and nonvanishing on K and holomorphic
on the interior of K, every ε > 0 and every T, there is t ≥ T with |f(s + it) - h(s)| < ε for
all s ∈ K. (The question writes an open set U with connected complement; the extra hypothesis
on the complement of K, kept in Voronin's theorem, is not needed for the claim and is omitted,
which only strengthens the statement.) "g tends to zero within the strip" is read as: for every
ε > 0 there is T with |g(z)| < ε whenever 1/2 ≤ Re z ≤ 1 and Im z ≥ T.

Stated here: (1) if f is universal and g tends to zero within the strip, then f + g is
universal; (2) g(z) = 1/(z^2 + 1), the comment's first example, tends to zero within the strip.

Credit: @yhay81

Not stated: universality of ζ itself (Voronin's theorem), the example e^{iz}, and any
classification of universal functions.
-/

namespace OMA.S_mo_430311

/-- Universality in the strip 1/2 < Re s < 1 (with arbitrarily large shifts). -/
def Universal (f : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → (∀ s ∈ K, 1 / 2 < s.re ∧ s.re < 1) →
    ∀ h : ℂ → ℂ, ContinuousOn h K → DifferentiableOn ℂ h (interior K) → (∀ s ∈ K, h s ≠ 0) →
      ∀ ε > 0, ∀ T : ℝ, ∃ t ≥ T, ∀ s ∈ K, ‖f (s + t * Complex.I) - h s‖ < ε

/-- g tends to zero within the strip 1/2 ≤ Re z ≤ 1 as Im z → +∞. -/
def TendsToZeroInStrip (g : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → T ≤ z.im → ‖g z‖ < ε

theorem main :
    (∀ f g : ℂ → ℂ, Universal f → TendsToZeroInStrip g → Universal (f + g)) ∧
    TendsToZeroInStrip (fun z => 1 / (z ^ 2 + 1)) := by
  sorry

end OMA.S_mo_430311
