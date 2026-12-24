import Mathlib

/-!
# Can the regularity argument for the solution of a parabolic PDE in Pinsky's paper be generalized?

Source: https://mathoverflow.net/questions/457465

Pinsky's regularity step bounds the Duhamel term of the mild formula for `∇u` by
`c ∫_0^t ∫_{ℝ^d} |∇_x p(s,x+z,y) - ∇_x p(s,x,y)| dy ds`, where `p` is the heat kernel of
`u_t = Δu` on `ℝ^d`, and uses the kernel estimate
`(*)  ∫ |∇_x p(s,x+z,y) - ∇_x p(s,x,y)| dy ≤ K s^(-(1+α)/2) |z|^α,  0 < α < 1`.

Reading of the questions (all integrals are Lebesgue integrals in `[0, ∞]`, so a divergent
integral is `⊤` and never a junk value):

* Question 1 (how is `(*)` proved, and where does the range `0 < α < 1` come from):
  - `(*)` holds, with `K` depending only on `d` and `α`, for every `α ∈ [0,1]`
    (it interpolates between the trivial bound `α = 0` and the mean value bound `α = 1`);
  - the time weight `s^(-(1+α)/2)` produced by `(*)` is integrable on `(0,t)` exactly when
    `α < 1`, and for every `0 < α < 1` the Duhamel term is indeed `α`-Hölder in `z`,
    uniformly in `x`.
* Question 2 (the same step for the singular coefficient `a(y) = |y|^(-N)`, `0 < N < d`,
  assuming `u` and `|∇u|` bounded, so that the nonlinear term is bounded by a constant times
  `|y|^(-N)`): the step now needs the weighted quantities
  `kerDiff d N s x z = ∫ |∇_x p(s,x+z,y) - ∇_x p(s,x,y)| |y|^(-N) dy` and
  `duhamel d N t x z = ∫_0^t kerDiff d N s x z ds`. We state:
  - the spatial estimate suggested in the post is true in the corrected, interpolated form
    `kerDiff d N s x z ≤ K s^(-(1+N+α)/2) |z|^α` for every `α ∈ [0,1]`
    (for `α = 1` this is the mean value bound `|z| s^(-1) s^(-N/2)` of the post);
  - if `N < 1`, then for every `α > 0` with `α + N < 1` the Duhamel term is `α`-Hölder in `z`,
    uniformly in `x`, so the regularity step goes through;
  - if `N ≥ 1`, the Duhamel term is infinite at `x = 0` for every `z ≠ 0`, so the step fails:
    the condition `N < d` of the post is not sufficient, the right condition is `N < 1`.
-/

namespace OMA.S_mo_457465

open MeasureTheory Real

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The heat kernel of `u_t = Δu` on `ℝ^d`: `p(s,x,y) = (4πs)^(-d/2) exp(-|x-y|^2/(4s))`. -/
noncomputable def heatKernel (d : ℕ) (s : ℝ) (x y : E d) : ℝ :=
  (4 * π * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * s))

/-- The gradient `∇_x p(s,x,y)` of the heat kernel in the variable `x`. -/
noncomputable def gradHeat (d : ℕ) (s : ℝ) (x y : E d) : E d :=
  gradient (fun x' => heatKernel d s x' y) x

/-- `∫_{ℝ^d} |∇_x p(s,x+z,y) - ∇_x p(s,x,y)| |y|^(-N) dy` (as an element of `[0, ∞]`). -/
noncomputable def kerDiff (d : ℕ) (N s : ℝ) (x z : E d) : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (‖gradHeat d s (x + z) y - gradHeat d s x y‖ * ‖y‖ ^ (-N))

/-- The Duhamel term `∫_0^t ∫_{ℝ^d} |∇_x p(s,x+z,y) - ∇_x p(s,x,y)| |y|^(-N) dy ds`. -/
noncomputable def duhamel (d : ℕ) (N t : ℝ) (x z : E d) : ENNReal :=
  ∫⁻ s in Set.Ioo 0 t, kerDiff d N s x z

theorem main :
    -- Question 1: the estimate `(*)` holds for every `α ∈ [0,1]`, in particular for `0 < α < 1`.
    (∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ K : ℝ, ∀ s : ℝ, 0 < s → ∀ x z : E d,
      ∫⁻ y, ENNReal.ofReal ‖gradHeat d s (x + z) y - gradHeat d s x y‖ ≤
        ENNReal.ofReal (K * s ^ (-(1 + α) / 2) * ‖z‖ ^ α)) ∧
    -- Question 1: the range `α < 1` is exactly the integrability of the time weight at `s = 0`,
    (∀ t : ℝ, 0 < t → ∀ α : ℝ, 0 ≤ α →
      ((∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ (-(1 + α) / 2))) < ⊤ ↔ α < 1)) ∧
    -- and for `0 < α < 1` the Duhamel term is `α`-Hölder in `z`, uniformly in `x`.
    (∀ d : ℕ, 1 ≤ d → ∀ t : ℝ, 0 < t → ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∀ x z : E d,
      ∫⁻ s in Set.Ioo 0 t, ∫⁻ y, ENNReal.ofReal ‖gradHeat d s (x + z) y - gradHeat d s x y‖ ≤
        ENNReal.ofReal (C * ‖z‖ ^ α)) ∧
    -- Question 2: the singular weight `|y|^(-N)`, `0 < N < d`.
    (∀ d : ℕ, ∀ N : ℝ, 0 < N → N < d →
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ K : ℝ, ∀ s : ℝ, 0 < s → ∀ x z : E d,
        kerDiff d N s x z ≤ ENNReal.ofReal (K * s ^ (-(1 + N + α) / 2) * ‖z‖ ^ α)) ∧
      (∀ t : ℝ, 0 < t → ∀ α : ℝ, 0 < α → α + N < 1 → ∃ C : ℝ, ∀ x z : E d,
        duhamel d N t x z ≤ ENNReal.ofReal (C * ‖z‖ ^ α)) ∧
      (1 ≤ N → ∀ t : ℝ, 0 < t → ∀ z : E d, z ≠ 0 → duhamel d N t 0 z = ⊤)) := by
  sorry

end OMA.S_mo_457465
