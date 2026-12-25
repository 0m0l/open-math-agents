import Mathlib

/-!
# Novikov Morse 1-form on the infinite cyclic cover `ℝ → S¹` and Laurent finiteness

Source: https://mathoverflow.net/q/280442 (question body: Novikov complex for a
closed Morse 1-form `ω` in an integral cohomology class, lifted to `π^* ω = df̂`
on the infinite cyclic cover `M̂`, zeros and Morse indices, descending flow,
and infinite downward extent of unstable manifolds).

Formalized results:
1. Infinite cyclic cover lift `f̂(x) = g(x) - c * x` of a closed 1-form on `S¹`
   with `2π`-periodic `C¹` function `g` and cohomology period `c > 0`:
   `f̂(x + 2π k) = f̂(x) - 2π c k` for all `k : ℤ`, `f̂` is unbounded below (as
   `k → +∞`) and unbounded above (as `k → -∞`), and `deriv f̂` is `2π`-periodic.
2. Concrete Morse 1-form `ω = (cos x - c) dx` (`f̂(x) = sin x - c * x`):
   - For `0 < c < 1` and every `k : ℤ`, `x_+ = arccos c + 2π k` is a
     nondegenerate local maximum (`f̂' = 0`, `f̂'' = -√(1 - c²) < 0`) and
     `x_- = -arccos c + 2π k` is a nondegenerate local minimum (`f̂' = 0`,
     `f̂'' = √(1 - c²) > 0`).
   - For `c > 1`, `ω` has no zeros anywhere on `ℝ`.
3. Gradient-flow monotonicity: along any differentiable curve `γ : ℝ → ℝ` with
   `γ'(t) = -f̂'(γ(t))`, `d/dt f̂(γ(t)) = -(f̂'(γ(t)))² ≤ 0`, with equality iff
   `f̂'(γ(t)) = 0`.
4. Novikov ring support finiteness: any coefficient sequence `a : ℤ → ℤ` with
   `{k ≤ M : a k ≠ 0}` finite for all `M : ℤ` is bounded below (exists `N : ℤ`
   with `a k = 0` for all `k < N`), and this property is closed under addition
   and integer shift `k ↦ k - m` (multiplication by `t^m`).

Not formalized: higher-dimensional Morse–Smale transversality, compactness of
broken trajectories, or homology of the Novikov complex `CN_*(M, ω; ℤ((t)))`.

Credit: @yhay81
-/

namespace OMA.S_mo_280442

/-- Novikov support condition: finitely many nonzero coefficients below every threshold `M`. -/
def IsNovikov (a : ℤ → ℤ) : Prop :=
  ∀ M : ℤ, {k : ℤ | k ≤ M ∧ a k ≠ 0}.Finite

/-- Lifted Morse 1-form potential on `ℝ → S¹`, nondegenerate critical points of `sin x - c x`, gradient-flow decrease, and Novikov finiteness support closure. -/
theorem main : (∀ (g : ℝ → ℝ) (c : ℝ), 0 < c → Differentiable ℝ g → (∀ x, g (x + 2 * Real.pi) = g x) → let fhat : ℝ → ℝ := fun x => g x - c * x; (∀ (x : ℝ) (k : ℤ), fhat (x + 2 * Real.pi * k) = fhat x - 2 * Real.pi * c * k) ∧ (∀ (x B : ℝ), ∃ k : ℤ, fhat (x + 2 * Real.pi * k) < B) ∧ (∀ (x B : ℝ), ∃ k : ℤ, B < fhat (x + 2 * Real.pi * k)) ∧ (∀ x, deriv fhat (x + 2 * Real.pi) = deriv fhat x)) ∧ (∀ c : ℝ, 0 < c → c < 1 → let f : ℝ → ℝ := fun x => Real.sin x - c * x; ∀ k : ℤ, let xp := Real.arccos c + 2 * Real.pi * k; let xm := -Real.arccos c + 2 * Real.pi * k; deriv f xp = 0 ∧ deriv (deriv f) xp = -Real.sqrt (1 - c ^ 2) ∧ deriv (deriv f) xp < 0 ∧ deriv f xm = 0 ∧ deriv (deriv f) xm = Real.sqrt (1 - c ^ 2) ∧ 0 < deriv (deriv f) xm) ∧ (∀ c : ℝ, 1 < c → ∀ x : ℝ, deriv (fun t => Real.sin t - c * t) x < 0) ∧ (∀ (f γ : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ f (γ t) → HasDerivAt γ (-deriv f (γ t)) t → HasDerivAt (fun s => f (γ s)) (-(deriv f (γ t)) ^ 2) t ∧ -(deriv f (γ t)) ^ 2 ≤ 0 ∧ (-(deriv f (γ t)) ^ 2 = 0 ↔ deriv f (γ t) = 0)) ∧ (∀ (a b : ℤ → ℤ) (m : ℤ), IsNovikov a → IsNovikov b → (∃ N : ℤ, ∀ k < N, a k = 0) ∧ IsNovikov (fun k => a k + b k) ∧ IsNovikov (fun k => a (k - m))) := by sorry

end OMA.S_mo_280442
