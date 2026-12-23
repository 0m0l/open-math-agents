import Mathlib

/-!
# Extremal bounds for support and radial functions of convex bodies (Lemma 4.1)

Source: https://arxiv.org/abs/2406.05635 (Lemma 4.1, `\label{lem41}`, citing `[CH, Lemma 2.6]`,
`main.tex` lines 395-403)
Credit: @yhay81

Claim (verbatim from Lemma 4.1): Let Ω ∈ K^n_o be a compact convex body in ℝ^n containing the
origin in its interior, let h and ρ be its support function and radial function respectively, and
let x_max, ξ_min ∈ S^{n-1} satisfy h(x_max) = max_{S^{n-1}} h and ρ(ξ_min) = min_{S^{n-1}} ρ.
Then:
1. max_{S^{n-1}} h = max_{S^{n-1}} ρ and min_{S^{n-1}} h = min_{S^{n-1}} ρ;
2. h(x) ≥ (x · x_max) h(x_max) for all x ∈ S^{n-1};
3. ρ(ξ) (ξ · ξ_min) ≥ ρ(ξ_min) for all ξ ∈ S^{n-1}.

Conventions (from Section 2.1, `main.tex` lines 210-216):
- ℝ^n is modeled as `EuclideanSpace ℝ (Fin n)` with `n ≥ 2` and inner product `inner ℝ`.
- S^{n-1} is `{x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1}`.
- K^n_o is the class of compact convex sets `Ω` with `0 ∈ interior Ω`.
- `supportFn Ω x = sSup {r | ∃ y ∈ Ω, r = inner ℝ x y}` (for compact nonempty `Ω`, this equals
  `max {x · y | y ∈ Ω}`).
- `radialFn Ω ξ = sSup {c | 0 < c ∧ c • ξ ∈ Ω}` (for compact convex `Ω` with `0 ∈ interior Ω`,
  this equals `max {c > 0 | c ξ ∈ Ω}`).
- Note: inequality (3) as printed in the paper has `≥` (likely a typo for `≤`, since for any
  `y = ρ(ξ) ξ ∈ Ω` the supporting hyperplane at `ρ(ξ_min) ξ_min` gives `y · ξ_min ≤ ρ(ξ_min)`).
  The printed claim is formalized faithfully without flipping the sign, and it is false even for
  the smooth, strictly convex, origin-symmetric unit ball.

Not stated here: the Gaussian chord Minkowski curvature flow equations and the a priori estimates
in Lemmas 3.1-3.2, 4.2-4.6, and Theorem 1.3.
-/

namespace OMA.S_arxiv_2406_05635

/-- Support function of a subset `Ω ⊆ ℝ^n`. -/
noncomputable def supportFn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ Ω, r = inner ℝ x y}

/-- Radial function of a subset `Ω ⊆ ℝ^n` with respect to the origin. -/
noncomputable def radialFn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ c • ξ ∈ Ω}

theorem main :
    ∀ (n : ℕ) (_ : 2 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact Ω → Convex ℝ Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ω →
      ∀ (x_max ξ_min : EuclideanSpace ℝ (Fin n)),
        ‖x_max‖ = 1 → ‖ξ_min‖ = 1 →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → supportFn Ω x ≤ supportFn Ω x_max) →
        (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 → radialFn Ω ξ_min ≤ radialFn Ω ξ) →
        (∃ ξ_max : EuclideanSpace ℝ (Fin n), ‖ξ_max‖ = 1 ∧
          (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 → radialFn Ω ξ ≤ radialFn Ω ξ_max) ∧
          supportFn Ω x_max = radialFn Ω ξ_max) ∧
        (∃ x_min : EuclideanSpace ℝ (Fin n), ‖x_min‖ = 1 ∧
          (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → supportFn Ω x_min ≤ supportFn Ω x) ∧
          supportFn Ω x_min = radialFn Ω ξ_min) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
          supportFn Ω x ≥ inner ℝ x x_max * supportFn Ω x_max) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ = 1 →
          radialFn Ω ξ * inner ℝ ξ ξ_min ≥ radialFn Ω ξ_min) := by
  sorry

end OMA.S_arxiv_2406_05635
