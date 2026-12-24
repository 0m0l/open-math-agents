import Mathlib

/-!
# Nikolov–Rafailov conjecture: a constant sum of (2n−2)-th powers of distances on one circle

Source: https://arxiv.org/abs/2612.15239 (the Nikolov–Rafailov conjecture as stated in the abstract
and Section 1 of v1; originally Conjecture 1 of https://arxiv.org/abs/1211.2975)

Let n ≥ 3 and let W = {w₁, …, wₙ} ⊂ ℂ be a set of n distinct points. Put
f_W(z) = ∑_{j=1}^{n} |z − w_j|^(2n−2). Suppose that f_W is constant on some circle
Γ = {z : |z − c| = ρ} with ρ > 0. Must W be the vertex set of a regular n-gon whose circumcircle
is concentric with Γ (that is, centred at c; its radius may differ from ρ)?

Conventions:
- The yes/no question is stated as the proposition it asks about, with the answer yes that
  Nikolov and Rafailov conjecture.
- W is a `Finset ℂ` with `W.card = n`, so its n points are distinct; |·| is the complex modulus
  `‖·‖`.
- f_W(z) is `∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2)`, a power with natural exponent; as n ≥ 3 the exponent
  2n − 2 ≥ 4 is not truncated.
- f_W is constant on Γ means: some real C equals f_W(z) for every z ∈ ℂ with `‖z - c‖ = ρ`. The
  centre c ∈ ℂ and the radius ρ > 0 are arbitrary.
- The vertex set of a regular n-gon with circumcentre c is `regularPolygon n c a`, the points
  c + a·exp(2πik/n) for k = 0, …, n − 1, with a ∈ ℂ, a ≠ 0: writing a = r·exp(iθ), the
  circumradius is r = ‖a‖ > 0 (it may differ from ρ) and θ fixes the rotation.
- All n ≥ 3, as in the source. The paper proves the cases 3 ≤ n ≤ 606 and the case where W lies
  in the closed disk bounded by Γ; it leaves n ≥ 607 open.

Not stated here: the known converse (for a regular n-gon centred at c, f_W is constant on every
circle centred at c).

Credit: @cenyejinxi
-/

namespace OMA.S_nikolov_rafailov_constant_powered_distance_sums

/-- The vertex set of the regular `n`-gon with centre `c` that has `c + a` as a vertex: the points
`c + a * exp (2πik/n)` for `0 ≤ k < n`. For `a ≠ 0` its circumradius is `‖a‖`. -/
noncomputable def regularPolygon (n : ℕ) (c a : ℂ) : Finset ℂ :=
  (Finset.range n).image fun k : ℕ =>
    c + a * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- Nikolov–Rafailov conjecture: if `n ≥ 3` distinct points `W` have a sum of `(2n−2)`-th powers
of distances that is constant on the circle `|z − c| = ρ` with `ρ > 0`, then `W` is the vertex set
of a regular `n`-gon centred at `c`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ W : Finset ℂ, W.card = n →
    ∀ c : ℂ, ∀ ρ : ℝ, 0 < ρ →
    (∃ C : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C) →
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon n c a := by
  sorry

end OMA.S_nikolov_rafailov_constant_powered_distance_sums
