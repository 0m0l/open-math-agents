import Mathlib
/-! # Gamma convergence for control problems with changing domains
https://mathoverflow.net/questions/297890

A constant control `a` drives the scalar integrator from zero along `path a` on [0,1]. Its energy is `a²`. Impose a changing terminal state constraint. The sequential Γ-liminf condition is written using all finite strict lower bounds; recovery here even gives eventual equality of costs.
-/
namespace OMA.S_mo_297890
open Filter Topology

def path (a t : ℝ) := a*t

noncomputable def cost (ε a : ℝ) : WithTop ℝ := if |path a 1| ≤ 1+ε then ↑(a^2) else ⊤

theorem main : (∀ a t : ℝ, HasDerivAt (path a) a t) ∧
  ∀ e : ℕ → ℝ, (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → ∀ a : ℝ,
    (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) → ∀ c : ℝ, (c : WithTop ℝ) < cost 0 a →
       ∀ᶠ n in atTop, (c : WithTop ℝ) < cost (e n) (u n)) ∧
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) ∧ ∀ᶠ n in atTop, cost (e n) (u n) = cost 0 a) := by sorry
end OMA.S_mo_297890
