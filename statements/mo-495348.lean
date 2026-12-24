import Mathlib

/-!
# Mountain-pass critical points, Morse index, and degeneracy (counterexample + nondegenerate case)

Source: https://mathoverflow.net/q/495348 (comment [1] claiming that a mountain-pass critical point
cannot be a local minimum and therefore has Morse index greater than 0).

The question asks whether a smooth positive radial ground-state solution of `(-Δ)^s u = f(u)` on
`ℝ^N` obtained via the mountain pass theorem necessarily has Morse index `1`. Comment [1] asserts
that since a mountain-pass solution cannot be a local minimum, its Morse index is greater than `0`.

That implication requires nondegeneracy (it fails when the Hessian is only negative semidefinite
or degenerate). We formalize two exact results:
1. Degenerate mountain-pass counterexample: the polynomial `J(x) = x² / 2 - x³ + 3 x⁴ / 4 - x⁵ / 5`
   on `ℝ` satisfies:
   - `J ∈ C^∞(ℝ)`, `J(0) = 0` is a strict local minimum (`J''(0) = 1 > 0`), and `J(2) = -2 / 5 < 0`;
   - mountain-pass geometry: `inf_{γ} sup_{t ∈ [0,1]} J(γ(t)) = 1 / 20` over all continuous paths
     `γ : ℝ → ℝ` with `γ(0) = 0, γ(1) = 2` (with separating wall `J(x) ≥ 1 / 20` for `|x| = 1`);
   - Palais–Smale condition at level `1 / 20`: every sequence `x_n` with `J(x_n) → 1 / 20` and
     `J'(x_n) → 0` admits a convergent subsequence;
   - `x = 1` achieves the mountain-pass value `J(1) = 1 / 20`, is a critical point (`J'(1) = 0`),
     and is NOT a local minimum of `J`;
   - yet `J''(1) = 0`, so the Morse index of `J` at `1` is `0` (`¬ ∃ v : ℝ, v * J''(1) * v < 0`).
2. Corrected nondegenerate criterion in finite dimensions: for any `f : (Fin n → ℝ) → ℝ` that is
   `C²` at `u` with symmetric Hessian `H` (`H i j = ∂_i ∂_j f(u)`), if `fderiv ℝ f u = 0`, `H` is
   invertible (`H.det ≠ 0`), and `u` is NOT a local minimum of `f`, then there exists a nonzero
   vector `v : Fin n → ℝ` with `vᵀ H v < 0` (so the Morse index is at least `1`).

What is not stated: the infinite-dimensional fractional-Laplacian PDE `(-Δ)^s u = f(u)` or the
upper bound Morse index `≤ 1` via Solimini–Lazer / Hofer Morse theory.

Credit: @yhay81
-/

namespace OMA.S_mo_495348

open scoped Matrix Topology

theorem main :
    -- 1. Degenerate C^∞ Palais–Smale mountain-pass functional with non-local-min critical point of Morse index 0.
    (let J : ℝ → ℝ := fun x => x ^ 2 / 2 - x ^ 3 + 3 * x ^ 4 / 4 - x ^ 5 / 5
     ContDiff ℝ (⊤ : ℕ∞) J ∧
     J 0 = 0 ∧
     J 2 = -(2 / 5 : ℝ) ∧
     (∀ x : ℝ, |x| = 1 → (1 / 20 : ℝ) ≤ J x) ∧
     (∀ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = 0 → γ 1 = 2 →
       ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 / 20 : ℝ) ≤ J (γ t)) ∧
     (∃ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = 2 ∧
       ∀ t ∈ Set.Icc (0 : ℝ) 1, J (γ t) ≤ 1 / 20) ∧
     (∀ seq : ℕ → ℝ,
       Filter.Tendsto (fun n => J (seq n)) Filter.atTop (𝓝 (1 / 20 : ℝ)) →
       Filter.Tendsto (fun n => deriv J (seq n)) Filter.atTop (𝓝 0) →
       ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (seq ∘ φ) Filter.atTop (𝓝 a)) ∧
     J 1 = 1 / 20 ∧
     deriv J 1 = 0 ∧
     (¬ IsLocalMin J 1) ∧
     deriv (deriv J) 1 = 0 ∧
     (¬ ∃ v : ℝ, v * deriv (deriv J) 1 * v < 0)) ∧
    -- 2. Nondegenerate critical point that is not a local minimum has strictly negative Hessian direction.
    (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      ContDiffAt ℝ (2 : ℕ) f u →
      fderiv ℝ f u = 0 →
      H.IsSymm →
      H.det ≠ 0 →
      (∀ v w : Fin n → ℝ,
        fderiv ℝ (fderiv ℝ f) u v w = v ⬝ᵥ H.mulVec w) →
      (¬ IsLocalMin f u) →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ H.mulVec v < 0) := by
  sorry

end OMA.S_mo_495348
