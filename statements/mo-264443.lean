import Mathlib

/-!
# A Chebyshev minimax problem on the round two-sphere

Source: https://mathoverflow.net/questions/264443

This addresses the optimization question, using the uniform norm suggested in
comment 652427. On the round two-sphere take height x relative to a fixed pole.
Approximate 2^(n−1) x^n by the restrictions of *all* polynomials of total
degree below n in the three ambient coordinates. These are the span of terms
p(x) y^b z^c with deg(p) + b + c < n. The normalization gives optimal
uniform error one, or 2^(1−n) for the unscaled height power.

The unique optimal residual as a function on the sphere is the zonal
polynomial T_n(x). In fact it suffices to impose the uniform constraint
only on the n+1 Chebyshev latitudes, including the two poles.
-/

namespace OMA.S_mo_264443

open Polynomial Polynomial.Chebyshev

abbrev Point := ℝ × ℝ × ℝ

def sphere : Set Point := {w | w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 1}

def latitudes (n : ℕ) : Set Point := {w | w ∈ sphere ∧ ∃ i ≤ n, w.1 = node n i}

def lower (n : ℕ) : Submodule ℝ (Point → ℝ) :=
  Submodule.span ℝ {f | ∃ (p : ℝ[X]) (b c : ℕ), p.natDegree + b + c < n ∧
    ∀ w : Point, f w = p.eval w.1 * w.2.1 ^ b * w.2.2 ^ c}

noncomputable def residual (n : ℕ) (f : Point → ℝ) (w : Point) : ℝ :=
  2 ^ (n - 1) * w.1 ^ n - f w

noncomputable def zonal (n : ℕ) (w : Point) : ℝ := (T ℝ n).eval w.1

theorem main : ∀ n : ℕ, 0 < n →
    (∃ f ∈ lower n, ∀ w, residual n f w = zonal n w) ∧
    (∀ w ∈ sphere, |zonal n w| ≤ 1) ∧
    (∀ f ∈ lower n, ∃ w ∈ latitudes n, 1 ≤ |residual n f w|) ∧
    (∀ f ∈ lower n, (∀ w ∈ latitudes n, |residual n f w| ≤ 1) ↔
      ∀ w ∈ sphere, residual n f w = zonal n w) := by
  sorry

end OMA.S_mo_264443
