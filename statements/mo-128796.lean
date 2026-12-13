import Mathlib

/-!
# Infinitely many planets on a line, with Newtonian gravity

Source: https://mathoverflow.net/questions/128796

Place a unit-mass planet at each integer point of the line, then move planet_0
to the point `ε` with `0 < ε < 1/2`, leaving planet_i at `i` for `i ≠ 0`. Apply
Newtonian gravity (G = 1, unit masses): the force on planet `i` from planet `j`
is `(x_j - x_i) / |x_j - x_i|^3 = sign(x_j - x_i) / (x_j - x_i)^2`, and the sum
over `j ≠ i` is absolutely convergent for the initial lattice configuration (this
is the convergence fact the source quotes).

This file formalizes the asker's main conjecture (sub-question 2 of the source):
planet_0 collides with planet_1, and that collision is the first one — no pair of
planets collides before the first time at which planet_0 meets planet_1.

Scope note. The source asks four sub-questions; only sub-question 2 ("will the
planet_0–planet_1 collision be the first?") is formalized here. Sub-question 1
("a positive amount of time before any collision") is implied by `T > 0` below
together with the fact that all positions are distinct at `t = 0`. Sub-questions 3
(turn-around) and 4 (time scale) are not formalized.

Modelling choices:
* Positions `x : ℝ → ℤ → ℝ` and velocities `v : ℝ → ℤ → ℝ` are functions of time.
  The second-order ODE `x_i'' = F_i(x)` is written as the first-order system
  `x_i' = v_i`, `v_i' = F_i(x)`, in the style of other dynamics statements in
  this repository.
* `forceAt cfg i` is the Newtonian force on planet `i` for a configuration
  `cfg : ℤ → ℝ`, and `forceDefinedAt cfg i` records the hypotheses needed for it
  to be meaningful: every other planet is at a distinct point (no collision
  involving `i`) and the force sum is absolutely convergent. The source promises
  absolute convergence for the initial configuration.
* `IsTrajectory x v` requires each position curve `x (·, i)` to be continuous on
  `[0, ∞)` and the ODE to hold (within `[0, ∞)`, one-sided at `0`) at every time
  `t ≥ 0` and planet `i` for which the force is defined. The ODE is not required
  at a collision time, where the force diverges; positions are still defined there
  so that collisions can be witnessed. The statement is `∀`-quantified over such
  trajectories (not `∃`): the source asks what the actual evolution does, and a
  `∀` form is faithful under the implicit uniqueness assumption while not allowing
  a single contrived trajectory to satisfy it.
* `initCond ε x v` fixes the initial configuration and zero initial velocities:
  `x (0, 0) = ε`, `x (0, i) = i` for `i ≠ 0`, and `v (0, i) = 0` for all `i`.

Vacuity note (honest). Nonemptiness of the carrier `{(x, v) | IsTrajectory x v ∧
initCond ε x v}` — i.e. existence of a global trajectory of this infinite coupled
system — is **not proved here** and is not a routine Picard–Lindelöf consequence:
the planets' forces are mutually coupled (each `x_i''` depends on every `x_j`),
so a per-planet Picard–Lindelöf argument is circular; a genuine existence proof
would require a fixed-point argument on a weighted Fréchet/ℓ∞ space of sequences
with uniform tail control. This is the source's standing physical assumption that
"Newtonian gravity applies". If no such trajectory exists, the implication in
`main` is vacuously true and the statement would need revision. We do not assert
nonemptiness; we flag it as the open precondition it is.
-/

namespace OMA.S_mo_128796

open Set

/-- The Newtonian force on planet `i` from a configuration `cfg`, summing the
pairwise forces `(x_j - x_i) / |x_j - x_i|^3 = sign(x_j - x_i) / (x_j - x_i)^2`
over all `j ≠ i` (G = 1, unit masses). The `j = i` term is `0`. Meaningful only
when `forceDefinedAt cfg i` holds. -/
noncomputable def forceAt (cfg : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, if j = i then (0 : ℝ) else (cfg j - cfg i) / |cfg j - cfg i| ^ 3

/-- The hypotheses needed for `forceAt cfg i` to be meaningful: no other planet
coincides with planet `i`, and the force sum is absolutely convergent. The `j`-th
summand has absolute value `1 / |x_j - x_i|^2`, which is the term summed here. -/
def forceDefinedAt (cfg : ℤ → ℝ) (i : ℤ) : Prop :=
  (∀ j : ℤ, j ≠ i → cfg j ≠ cfg i) ∧
    Summable (fun j : ℤ => if j = i then (0 : ℝ) else 1 / |cfg j - cfg i| ^ 2)

/-- `(x, v)` is a Newtonian trajectory of the infinite line of planets on
`[0, ∞)`: each position curve `x (·, i)` is continuous on `[0, ∞)`, and wherever
the force on planet `i` is defined at time `t ≥ 0`, `x_i` has derivative `v_i`
and `v_i` has derivative the force, both within `[0, ∞)` (one-sided at `0`). The
ODE is not enforced at collision times, where the force diverges. -/
def IsTrajectory (x v : ℝ → ℤ → ℝ) : Prop :=
  (∀ i : ℤ, ContinuousOn (fun t : ℝ => x t i) (Ici 0)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ i : ℤ,
      forceDefinedAt (x t) i →
        HasDerivWithinAt (fun s : ℝ => x s i) (v t i) (Ici 0) t ∧
          HasDerivWithinAt (fun s : ℝ => v s i) (forceAt (x t) i) (Ici 0) t

/-- The initial conditions: planet `0` starts at `ε`, every other planet `i` at
`i`, and all initial velocities are `0`. -/
def initCond (ε : ℝ) (x v : ℝ → ℤ → ℝ) : Prop :=
  x 0 0 = ε ∧ (∀ i : ℤ, i ≠ 0 → x 0 i = i) ∧ ∀ i : ℤ, v 0 i = 0

/-- A collision occurs at time `t` if two distinct planets coincide. -/
def collisionAt (x : ℝ → ℤ → ℝ) (t : ℝ) : Prop :=
  ∃ i j : ℤ, i ≠ j ∧ x t i = x t j

/-- The asker's main conjecture (source, sub-question 2): for every trajectory
with the prescribed initial data, the first time `T ≥ 0` at which planet_0 and
planet_1 meet exists and is positive, `x (T, 0) = x (T, 1)`, and no pair of
planets collides at any time `t ∈ [0, T)`. The `∀` over trajectories matches the
source's implicit deterministic reading; it is the stronger, faithful form
(unlike an `∃` version, which a single contrived trajectory could satisfy). -/
theorem main :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∀ (x v : ℝ → ℤ → ℝ), IsTrajectory x v → initCond ε x v →
        ∃ T : ℝ,
          0 < T ∧
            x T 0 = x T 1 ∧
            T = sInf {t : ℝ | 0 ≤ t ∧ x t 0 = x t 1} ∧
            (∀ t : ℝ, 0 ≤ t → t < T → ¬ collisionAt x t) := by
  sorry

end OMA.S_mo_128796
