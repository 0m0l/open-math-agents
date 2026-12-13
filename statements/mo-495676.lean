import Mathlib

/-!
# The limit `p → 1⁻` of optimal transport plans for the concave cost `‖x - y‖ ^ p`

Source: https://mathoverflow.net/questions/495676
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

Let `μ, ν` be probability measures on `ℝ^d` without atoms, supported on a compact set (plus
reasonable further assumptions). For `0 < p < 1` the optimal transport plan `π_p` for the concave
cost `c_p(x, y) = ‖x - y‖ ^ p` (Euclidean norm) is unique and depends continuously on `p`
(Bogachev and Popova, arXiv:2111.13014, as quoted by the asker). The asker's natural conjecture:
as `p → 1⁻` the plans `π_p` converge (weakly), and the limit plan
* is supported on transport rays (Sudakov's rays of the `p = 1` problem), and
* satisfies McCann's no-crossing condition (anti-monotonicity) on each transport ray.
The asker asks whether this is known and, if not, whether it can be proved. We state the
conjecture. (The `p → 1⁺` analogue, with a limit that is monotone on rays, is due to Ambrosio and
Pratelli.)

Status: no answers on MathOverflow. A recent preprint, Y. Kanoria, The Generalized Excursion
Coupling as the Limit of Concave Optimal Transport, arXiv:2609.13587 (September 2026), states (in
its abstract) that for mutually singular `μ, ν` of equal finite mass with finite first moments and
`μ` absolutely continuous, the optimal maps for strictly concave perturbations of the distance,
including `‖x - y‖ ^ (1 - ε)` under an `‖x‖ log (1 + ‖x‖)` moment condition, converge in
`μ`-measure to one limit obtained by applying the one-dimensional excursion coupling (which is
nested, i.e. non-crossing) on each maximal transport ray, proving a conjecture of Juillet (who did
the case `d = 1`). This appears to settle the conjecture when `μ` and `ν` are mutually singular;
the overlapping case allowed below (where common mass stays put) we did not check in the paper.

Sanity (independent Python computation, not used in the statement; `d = 1`, `200` atoms per
measure, exact assignment problem for `p = 0.5, 0.9, 0.99, 0.999`): `U[0,1] → U[1,2]` gives
`x ↦ 2 - x` for every `p` (intervals nested, no crossing, all pairs on the ray `u(x) = -x`);
`U[0,2] → U[1,3]` keeps `[1,2]` in place and sends `x ↦ 3 - x` on `[0,1]` (no crossing); the
density `2x` on `[0,1]` to `U[0.5,2]`: no crossing for every `p`, and at `p = 0.999` all pairs go
rightwards, i.e. lie on the ray of `u(x) = -x`, as they must in the limit, while for `p = 0.5` some
pairs go leftwards (so the ray condition is a genuine property of the limit only).

Conventions:
* `E d = EuclideanSpace ℝ (Fin d)` with `d ≥ 1`; `‖·‖` is the Euclidean norm.
* Reasonable assumptions (our choice): `μ, ν` are probability measures (equal mass, normalized to
  `1`), absolutely continuous with respect to Lebesgue measure (hence without atoms), and both
  give full mass to one compact set `K`. We do not assume `μ, ν` mutually singular.
* A coupling of `μ, ν` is a measure `π` on `E × E` with marginals `π.map Prod.fst = μ` and
  `π.map Prod.snd = ν`. Costs are lower integrals `∫⁻ ENNReal.ofReal (c x y) ∂π` (no
  integrability junk). `π` is optimal for `c_p` if it is a coupling whose cost is `≤` the cost
  of every coupling. Existence and uniqueness of optimal plans are not assumed: the statement
  says that there is one plan `πstar` such that EVERY family `p ↦ π p` of optimal plans for
  `c_p`, `0 < p < 1`, converges to `πstar` as `p → 1⁻`. Under the known uniqueness this is
  exactly the convergence of the unique optimal plans. Convergence is in Mathlib's topology of
  weak convergence of probability measures on `E × E` (`MeasureTheory.ProbabilityMeasure`).
* `W1 μ ν` is the infimum of the `c_1`-costs of couplings. A Kantorovich potential is a
  `1`-Lipschitz `u : E → ℝ` with `∫ u dμ - ∫ u dν = W1 μ ν` (the integrals exist because `u` is
  continuous and `μ, ν` have compact support; when `μ = ν` every `1`-Lipschitz `u` qualifies).
* Transport rays: a segment `[a, b]` is a transport segment of `u` if `u a - u b = ‖a - b‖`; then
  `u` decreases at unit rate along `[a, b]` from `a` to `b`. Sudakov's transport rays are the
  maximal transport segments. Points lie on a common transport ray iff they lie on a common
  transport segment (every transport segment lies in a maximal one when maximal ones exist; we
  use transport segments so as not to need maximality, since `u` is defined on all of `ℝ^d`).
  A pair `(x, y)` lies on a transport ray iff `u x - u y = ‖x - y‖` (for `x = y` this holds
  trivially; diagonal pairs, i.e. mass at rest, are allowed). Supported on transport rays means:
  for `πstar`-almost every `(x, y)`, `u x - u y = ‖x - y‖`. This is required for every
  Kantorovich potential `u` (for a `W1`-optimal plan it holds for every potential iff for one).
* McCann's no-crossing (anti-monotonicity) condition on a ray, after McCann, Exact solutions to
  the transportation problem on the line (Proc. R. Soc. Lond. A 455, 1999) and Gangbo and McCann,
  The geometry of optimal transportation (Acta Math. 177, 1996): if `(x, y)` and `(x', y')` both
  lie on one transport ray `[a, b]`, parametrized by arclength `s(z) = ‖z - a‖` (so
  `s x ≤ s y` and `s x' ≤ s y'`), then the intervals `[s x, s y]` and `[s x', s y']` are nested
  or disjoint, never partially overlapping: forbidden is `s x < s x' < s y < s y'` (and the same
  with the two pairs swapped). Degenerate pairs `x = y` never violate it. Concavity forces this:
  for interleaved intervals, swapping the targets produces nested intervals with the same total
  length and smaller total cost. Anti-monotone on each ray means: there is a set `Γ` of full
  `πstar`-measure, all of whose pairs lie on transport rays, such that no two pairs of `Γ` on a
  common transport ray cross. This is again required for every Kantorovich potential `u`.
* The conclusion also records that `πstar` is a coupling of `μ, ν` (automatic for a weak limit of
  couplings).
-/

namespace OMA.S_mo_495676

open MeasureTheory Filter Topology Set

/-- `ℝ^d` with the Euclidean norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- `π` is a coupling (transport plan) of `μ` and `ν`. -/
def IsCoupling (μ ν : Measure (E d)) (π : Measure (E d × E d)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The total cost `∫ c dπ` of a plan, as a lower integral. -/
noncomputable def planCost (c : E d → E d → ℝ) (π : Measure (E d × E d)) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π

/-- The concave cost `c_p(x, y) = ‖x - y‖ ^ p`. -/
noncomputable def powCost (p : ℝ) (x y : E d) : ℝ := ‖x - y‖ ^ p

/-- `π` is an optimal plan between `μ` and `ν` for the cost `c`. -/
def IsOptimalPlan (c : E d → E d → ℝ) (μ ν : Measure (E d)) (π : Measure (E d × E d)) : Prop :=
  IsCoupling μ ν π ∧ ∀ π' : Measure (E d × E d), IsCoupling μ ν π' → planCost c π ≤ planCost c π'

/-- The Wasserstein-1 distance: the infimal `‖x - y‖`-cost over couplings. -/
noncomputable def W1 (μ ν : Measure (E d)) : ENNReal :=
  ⨅ (π : Measure (E d × E d)) (_ : IsCoupling μ ν π), planCost (fun x y => ‖x - y‖) π

/-- `u` is a Kantorovich potential of the `p = 1` problem:
`u` is `1`-Lipschitz and `∫ u dμ - ∫ u dν = W1 μ ν`. -/
def IsKantorovichPotential (μ ν : Measure (E d)) (u : E d → ℝ) : Prop :=
  LipschitzWith 1 u ∧ ENNReal.ofReal ((∫ x, u x ∂μ) - ∫ x, u x ∂ν) = W1 μ ν

/-- `[a, b]` is a transport segment of `u`: `u` decreases at unit rate from `a` to `b`. -/
def IsTransportSegment (u : E d → ℝ) (a b : E d) : Prop :=
  u a - u b = ‖a - b‖

/-- The pair `(x, y)` lies on a transport ray of `u`, moving in the direction of the ray. -/
def OnTransportRay (u : E d → ℝ) (z : E d × E d) : Prop :=
  IsTransportSegment u z.1 z.2

/-- The pairs `z, w` cross on a common transport ray of `u`: all four points lie on a transport
segment `[a, b]`, and with the arclength parameter `s = ‖· - a‖` the intervals
`[s z.1, s z.2]` and `[s w.1, s w.2]` partially overlap (strictly interleave). -/
def CrossOnRay (u : E d → ℝ) (z w : E d × E d) : Prop :=
  ∃ a b : E d, IsTransportSegment u a b ∧
    z.1 ∈ segment ℝ a b ∧ z.2 ∈ segment ℝ a b ∧ w.1 ∈ segment ℝ a b ∧ w.2 ∈ segment ℝ a b ∧
    ((‖z.1 - a‖ < ‖w.1 - a‖ ∧ ‖w.1 - a‖ < ‖z.2 - a‖ ∧ ‖z.2 - a‖ < ‖w.2 - a‖) ∨
     (‖w.1 - a‖ < ‖z.1 - a‖ ∧ ‖z.1 - a‖ < ‖w.2 - a‖ ∧ ‖w.2 - a‖ < ‖z.2 - a‖))

/-- `π` is supported on the transport rays of `u` and satisfies McCann's no-crossing
(anti-monotonicity) condition on each ray: some full-measure set `Γ` consists of pairs on
transport rays, no two of which cross on a common ray. -/
def SupportedOnRaysAntiMonotone (u : E d → ℝ) (π : Measure (E d × E d)) : Prop :=
  ∃ Γ : Set (E d × E d), MeasurableSet Γ ∧ π Γᶜ = 0 ∧
    (∀ z ∈ Γ, OnTransportRay u z) ∧ ∀ z ∈ Γ, ∀ w ∈ Γ, ¬ CrossOnRay u z w

/-- The conjecture: the optimal plans for `‖x - y‖ ^ p` converge weakly as `p → 1⁻` to a plan that
is supported on the transport rays and anti-monotone (non-crossing) on each ray. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (μ ν : ProbabilityMeasure (E d)),
    (μ : Measure (E d)) ≪ volume → (ν : Measure (E d)) ≪ volume →
    (∃ K : Set (E d), IsCompact K ∧ (μ : Measure (E d)) Kᶜ = 0 ∧ (ν : Measure (E d)) Kᶜ = 0) →
    ∃ πstar : ProbabilityMeasure (E d × E d),
      IsCoupling (d := d) (μ : Measure (E d)) (ν : Measure (E d))
        (πstar : Measure (E d × E d)) ∧
      (∀ π : ℝ → ProbabilityMeasure (E d × E d),
        (∀ p ∈ Ioo (0 : ℝ) 1, IsOptimalPlan (d := d) (powCost p) (μ : Measure (E d))
          (ν : Measure (E d)) (π p : Measure (E d × E d))) →
        Tendsto π (𝓝[<] 1) (𝓝 πstar)) ∧
      ∀ u : E d → ℝ, IsKantorovichPotential (d := d) (μ : Measure (E d)) (ν : Measure (E d)) u →
        SupportedOnRaysAntiMonotone (d := d) u (πstar : Measure (E d × E d)) := by
  sorry

end OMA.S_mo_495676
