import Mathlib

/-!
Source: https://mathoverflow.net/questions/457346
Credit: @Kay0k1

One-dimensional linear Bellman equation over an arbitrary nonempty index set A
with bounded nonnegative diffusion coefficients a : A → ℝ and Lipschitz
forcing f : ℝ → ℝ (not assumed differentiable). For the quadratic-in-space
ansatz u(x, t) = c * x^2 + d * x + g(t) with c > 0 and g'(t) = f(t) - 2*c*sup_ν a(ν):
1. u satisfies the exact Bellman PDE u_t(x,t) + sup_{ν ∈ A} (a ν * u_{xx}(x,t)) = f(t).
2. u_t is K-Lipschitz in t (hence continuous) whenever f is K-Lipschitz.
3. u_{xx} is globally constant equal to 2*c (hence continuous), giving classical C^{2,1} regularity.
Scope: spatially quadratic solutions with constant-coefficient operators over arbitrary A,
not general multidimensional viscosity solutions with variable coefficients.
-/

namespace OMA.S_mo_457346

theorem main :
  ∀ {A : Type*} [Nonempty A] (a : A → ℝ) (_ha_nn : ∀ ν, 0 ≤ a ν)
    (_ha_bdd : BddAbove (Set.range a))
    (c d : ℝ) (_hc : 0 < c)
    (f g : ℝ → ℝ) (K : NNReal)
    (_hf_lip : LipschitzWith K f)
    (_hg : ∀ t, HasDerivAt g (f t - 2 * c * ⨆ ν, a ν) t),
    let u := fun x t => c * x ^ 2 + d * x + g t
    (∀ x t, deriv (u x) t + (⨆ ν, a ν * deriv (deriv (fun y => u y t)) x) = f t) ∧
    (∀ x, LipschitzWith K (fun t => deriv (u x) t)) ∧
    (∀ t, Continuous (fun x => deriv (deriv (fun y => u y t)) x)) := by
  sorry

end OMA.S_mo_457346
