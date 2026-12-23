import Mathlib

/-!
# Which plane curves can be harmonically parametrized? (curves lying on a line)
Source: https://mathoverflow.net/questions/351845

A closed oriented curve is a continuous map `f : Circle → ℂ` modulo reparametrisation by
orientation-preserving homeomorphisms of the circle.  Every such homeomorphism lifts to a
continuous strictly increasing `g : ℝ → ℝ` with `g (θ + 2π) = g θ + 2π`, and the reparametrised
map is `θ ↦ f (exp (i g θ))`.  The curve is `k₀`-harmonically parametrizable when some
reparametrisation has Fourier coefficients `c_k = (1/2π) ∫₀^{2π} f(e^{i g θ}) e^{-ikθ} dθ`
equal to `0` for all `k < k₀`.

Answer, for curves lying on a straight line (a degenerate family which the Jordan curve
criterion does not cover):
* such a curve is `k₀`-harmonically parametrizable for some `k₀ ≥ 0` only if it is constant
  (so "harmonically parametrizable" fails for every non-constant curve on a line, e.g. a segment
  traversed forth and back, even though all its winding numbers vanish);
* for `k₀ = -1` the situation is different: the segment `[-1, 1]` traversed forth and back
  (the curve `z ↦ Re z`) is `(-1)`-harmonically parametrizable.
-/

namespace OMA.S_mo_351845

/-- `f` is `k₀`-harmonically parametrizable. -/
def IsHarm (k₀ : ℤ) (f : Circle → ℂ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ θ, g (θ + 2 * Real.pi) = g θ + 2 * Real.pi) ∧
    ∀ k : ℤ, k < k₀ →
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Circle.exp (g θ)) * Complex.exp (-(k : ℂ) * θ * Complex.I) = 0

theorem main :
    (∀ (k₀ : ℤ) (f : Circle → ℂ), 0 ≤ k₀ → Continuous f →
      (∃ a b : ℂ, ∀ z, ∃ t : ℝ, f z = a + t * b) → IsHarm k₀ f → ∃ c : ℂ, ∀ z, f z = c) ∧
    (IsHarm (-1) (fun z : Circle => ((z : ℂ).re : ℂ)) ∧
      ¬ ∃ c : ℂ, ∀ z : Circle, (((z : ℂ).re : ℂ)) = c) := by
  sorry

end OMA.S_mo_351845
