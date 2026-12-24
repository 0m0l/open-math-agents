import Mathlib

/-!
# Does the failure probability of Bulatov's trace inequality vanish for large dimension?

Source: https://mathoverflow.net/questions/485413/trace-inequality-involving-random-projections
(the question; the precise limit question is the one posed on Left to Solve,
https://lefttosolve.com/p/mo-485413-large-power)

Bulatov observes empirically that, for `s ≥ 1`,
`tr(A^(2s)) ≤ ‖A^s‖_F^2 ≤ tr(A^s)`, where `A = ∏_(i=1)^d (I - v_i v_iᵀ)` is a product of random
projections and `v_1, …, v_d` are i.i.d. uniform on the unit sphere `S^(d-1)` of `ℝ^d`. The lower
bound appears to hold always; the upper bound appears to require large `d` or `s`.

As posed on Left to Solve: let `d ≥ 3`, let `v_1, …, v_d` be independent, uniformly distributed
unit vectors in `ℝ^d`, put `A = (I - v_d v_dᵀ) ⋯ (I - v_1 v_1ᵀ)` and, for a positive integer `s`,
let `p_(d,s) = Pr(tr(A^s) < ‖A^s‖_F^2)`, the probability that the upper inequality
`‖A^s‖_F^2 ≤ tr(A^s)` fails. For each fixed `d ≥ 3` the limit of `p_(d,s)` as `s → ∞` is known to
exist (it is half the probability that the dominant eigenvalue of `A` is nonreal). Question: is it
true that `lim_(d → ∞) lim_(s → ∞) p_(d,s) = 0`?

Conventions:
- The yes/no question is stated as the proposition it asks about: the iterated limit is `0`.
- `ℝ^d` is `EuclideanSpace ℝ (Fin d)` and `S^(d-1)` is `Metric.sphere 0 1` in it; the vector
  `v_(i+1)` is the coordinate `i : Fin d` (indices `0, …, d-1`).
- The uniform distribution on `S^(d-1)` is Mathlib's surface measure `volume.toSphere` (for a Haar
  measure `μ`, `μ.toSphere s = d * μ (Ioo 0 1 • s)`) divided by its total mass; it is the
  rotation-invariant probability measure on the sphere. Independence is the product measure
  `Measure.pi` of `d` copies.
- `v vᵀ` is `Matrix.vecMulVec v v`, `I` is `1`, and the ordered product
  `(I - v_d v_dᵀ) ⋯ (I - v_1 v_1ᵀ)` is the reversed `List.ofFn` product, with `v_d` leftmost.
  (The question writes `∏_(i=1)^d` without an order; the opposite order gives `Aᵀ`, which has the
  same `tr(A^s)` and `‖A^s‖_F`, so the event does not depend on this choice.)
- `tr` is `Matrix.trace`, `‖M‖_F^2` is written out as the sum of the squared entries of `M`, and the
  inequality defining the event is strict, as in the source.
- Probabilities are the `ℝ≥0∞`-valued measure of the event.
- The inner limit is a `limsup` over `s → ∞` in `ℝ≥0∞` (always defined, no junk value): it equals
  `lim_(s → ∞) p_(d,s)` whenever that limit exists, which the source states for every `d ≥ 3`.
  Since `p_(d,s) ≥ 0`, the statement says: for every `ε > 0`, for all large `d`, `p_(d,s) < ε`
  for all large `s`.
- Both limits are along `atTop` in `ℕ`, so the ranges `d ≥ 3` and `s ≥ 1` do not change the
  statement; the values at `d < 3` or `s = 0` are irrelevant.

Not stated here: the lower inequality `tr(A^(2s)) ≤ ‖A^s‖_F^2`, the explanation the MathOverflow
question asks for, the known formula for the fixed-`d` limit, and the equivalent reformulation
through the dominant eigenvalue of `A`.

Credit: @cenyejinxi
-/

namespace OMA.S_mo_485413_large_power

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The unit sphere `S^(d-1)` of `ℝ^d = EuclideanSpace ℝ (Fin d)`. -/
abbrev UnitSphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The uniform probability measure on `S^(d-1)`: the surface measure `volume.toSphere`
divided by its total mass. -/
noncomputable def uniformSphere (d : ℕ) : Measure (UnitSphere d) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The joint law of `d` independent uniform unit vectors in `ℝ^d`;
the coordinate `i : Fin d` is the vector `v_(i+1)`. -/
noncomputable def law (d : ℕ) : Measure (Fin d → UnitSphere d) :=
  Measure.pi fun _ => uniformSphere d

/-- The orthogonal projection `I - x xᵀ` for a unit vector `x`. -/
noncomputable def proj {d : ℕ} (x : UnitSphere d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec (fun j => (x : EuclideanSpace ℝ (Fin d)) j)
    (fun j => (x : EuclideanSpace ℝ (Fin d)) j)

/-- `A = (I - v_d v_dᵀ) ⋯ (I - v_1 v_1ᵀ)`, with `v_(i+1) = v i`. -/
noncomputable def matA {d : ℕ} (v : Fin d → UnitSphere d) : Matrix (Fin d) (Fin d) ℝ :=
  (List.ofFn fun i => proj (v i)).reverse.prod

/-- `p_(d,s) = Pr(tr(A^s) < ‖A^s‖_F^2)`: the probability that `‖A^s‖_F^2 ≤ tr(A^s)` fails. -/
noncomputable def failProb (d s : ℕ) : ℝ≥0∞ :=
  law d {v | Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}

theorem main :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_485413_large_power
