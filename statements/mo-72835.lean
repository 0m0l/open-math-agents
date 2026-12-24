import Mathlib

/-!
# Newton Polygon of `[p](X)` for a Supersingular Elliptic Curve Formal Group

Source: https://mathoverflow.net/questions/72835 (question body defining
`P_0 = (1, e)`, `P_1 = (p, e_1)`, and `P_2 = (p^2, 0)` as the key points of
the Newton polygon of `[p](X) = p X + ... + a_p X^p + ... + a_{p^2} X^{p^2} + ...`
for a supersingular elliptic curve over a ramified extension `K / ℚ_p` with
`ν(p) = e`, `ν(a_p) = e_1`, `ν(a_{p^2}) = 0`).

This statement formalizes four exact convex-geometric/valuation pillars
directly from the question:

1. **Exact single-segment vs two-segment Newton polygon criterion:**
   for any real `p > 1`, `e > 0`, and `e₁ ∈ ℝ`, the point `P₁ = (p, e₁)` lies on
   or above the chord `P₀ P₂` connecting `P₀ = (1, e)` and `P₂ = (p^2, 0)`
   (single segment!) **iff** `e * p ≤ (p + 1) * e₁`!
2. **Exact strict slope convexity in the two-segment case:**
   when `(p + 1) * e₁ < e * p` (so `P₁` lies strictly below `P₀ P₂`!), the
   left slope `s₁ := (e₁ - e) / (p - 1)` and right slope
   `s₂ := -e₁ / (p ^ 2 - p)` satisfy **`s₁ < -e / (p ^ 2 - 1) < s₂`**
   (strictly increasing slopes — lower convex hull is the 2-segment polygonal
   path `P₀ → P₁ → P₂`!)!
3. **Exact Vieta valuation sum identity (`∑ v(α) = e = ν(p)`):**
   - single segment (`p^2 - 1` roots of valuation `e / (p^2 - 1)`):
     `(p ^ 2 - 1) * (e / (p ^ 2 - 1)) = e`!
   - two segments (`p - 1` roots of valuation `(e - e₁) / (p - 1)` and
     `p^2 - p` roots of valuation `e₁ / (p^2 - p)`):
     `(p - 1) * ((e - e₁) / (p - 1)) + (p ^ 2 - p) * (e₁ / (p ^ 2 - p)) = e`!
4. **Canonical unramified case (`e = 1, e₁ ≥ 1`):**
   for every prime `p ≥ 2`, if `e = 1` and `1 ≤ e₁`, then `(p + 1) * e₁ ≥ p + 1 > p = e * p`,
   forcing the **single segment** `P₀ P₂` (so ALL `p^2 - 1` nonzero `p`-torsion
   points have valuation `1 / (p^2 - 1)`!)!

What is not formalized: formal group laws of elliptic curves over DVRs or
Coleman's canonical subgroup theory.

Credit: @yhay81
-/

namespace OMA.S_mo_72835

theorem main :
    (∀ (p e e₁ : ℝ), 1 < p →
      let yChord : ℝ := e * (p ^ 2 - p) / (p ^ 2 - 1)
      (yChord ≤ e₁ ↔ e * p ≤ (p + 1) * e₁) ∧
      (e₁ < yChord ↔ (p + 1) * e₁ < e * p)) ∧
    (∀ (p e e₁ : ℝ), 1 < p → (p + 1) * e₁ < e * p →
      (e₁ - e) / (p - 1) < -e / (p ^ 2 - 1) ∧
      -e / (p ^ 2 - 1) < -e₁ / (p ^ 2 - p) ∧
      (e₁ - e) / (p - 1) < -e₁ / (p ^ 2 - p)) ∧
    (∀ (p e e₁ : ℝ), 1 < p →
      ((p ^ 2 - 1) * (e / (p ^ 2 - 1)) = e) ∧
      ((p - 1) * ((e - e₁) / (p - 1)) + (p ^ 2 - p) * (e₁ / (p ^ 2 - p)) = e)) ∧
    (∀ (p e₁ : ℝ), 2 ≤ p → 1 ≤ e₁ →
      1 * p < (p + 1) * e₁ ∧ (1 : ℝ) * (p ^ 2 - p) / (p ^ 2 - 1) < e₁) := by
  sorry

end OMA.S_mo_72835
