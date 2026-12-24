import Mathlib

/-!
# Torquato–Stillinger exponential improvement of Minkowski's sphere packing lower bound

Source: https://arxiv.org/abs/2608.00920 (the question as posed on the Left to Solve problem page; the
Torquato–Stillinger conjecture it asks about is recalled in the abstract and in eq. (3) of v4)

Let φ_max(d) denote the maximal density of a packing of congruent balls in ℝ^d. Minkowski proved
φ_max(d) ≥ ζ(d) 2^(-(d-1)), so φ_max(d) ≥ 2^(-(1+o(1))d), and no lower bound of a better exponential
order is known. Is there an absolute constant c > 0 such that

  φ_max(d) ≥ 2^(-(1-c+o(1))d)   (d → ∞)?

Equivalently, is limsup_{d → ∞} (-(1/d) log₂ φ_max(d)) < 1? Torquato and Stillinger conjectured more
precisely that the rate α ≈ 0.7786524795 is achievable; that stronger form is not asked.

Conventions:
- The yes/no question is stated in the affirmative, as Torquato and Stillinger conjecture: there is a
  real c > 0 with 2^(-(1-c)d) ≤ φ_max(d) for all sufficiently large d : ℕ (Filter.atTop). This is
  equivalent to the o(1) form: an o(1) term is eventually at most c/2, so the o(1) bound with c gives
  the bound without o(1) with c/2, and conversely take the o(1) term to be 0.
- ℝ^d is EuclideanSpace ℝ (Fin d) with the Euclidean distance and its Lebesgue measure volume.
- Balls of radius 1: density is invariant under scaling, so φ_max(d) does not depend on the common
  radius. A packing is given by its set X of centres, any two distinct centres at distance at least 2,
  so the open unit balls around them are pairwise disjoint (they may touch). X may be empty or infinite.
- The density of a packing is its upper density, as usual: the lim sup as R → ∞ (R real) of the
  fraction volume (P ∩ B(0,R)) / volume (B(0,R)) of the open ball B(0,R) of radius R around the origin
  covered by the union P of the open unit balls around the centres (closed balls give the same volumes).
  These fractions lie in [0, 1]; they are computed in ℝ≥0∞, where lim sup is always defined.
- φ_max(d) is the supremum of these densities over all packings, taken in ℝ≥0∞ (a complete lattice,
  so it is the true supremum, never a junk value). The bound 2^(-(1-c)d) is Real.rpow with base 2,
  mapped to ℝ≥0∞ by ENNReal.ofReal.

Not stated here: the stronger conjectured rate α ≈ 0.7786524795; the paper's own lower bounds on
φ_max(d), which are conditional on the Torquato–Stillinger realizability conjecture; and its results on
the Cohn–Elkies linear program.

Credit: @cenyejinxi
-/

namespace OMA.S_torquato_stillinger_exponential_sphere_packing_lower_bound

open MeasureTheory Filter
open scoped ENNReal

/-- A packing of unit balls in ℝ^d, given by its set of centres: distinct centres are at distance at
least 2, so the open balls of radius 1 around them are pairwise disjoint. -/
def IsUnitBallPacking {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  X.Pairwise fun x y => 2 ≤ dist x y

/-- The fraction of the open ball of radius `R` around the origin that is covered by the open unit
balls around the points of `X`. -/
noncomputable def coveredFraction {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) : ℝ≥0∞ :=
  volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball 0 R) /
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)

/-- The (upper) density of the packing with centre set `X`: the lim sup, as `R → ∞`, of the covered
fraction of the ball of radius `R` around the origin. -/
noncomputable def packingDensity {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  limsup (coveredFraction X) atTop

/-- `φ_max(d)`: the supremum of the densities of all packings of unit balls in ℝ^d. -/
noncomputable def phiMax (d : ℕ) : ℝ≥0∞ :=
  ⨆ (X : Set (EuclideanSpace ℝ (Fin d))) (_ : IsUnitBallPacking X), packingDensity X

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ENNReal.ofReal ((2 : ℝ) ^ (-(1 - c) * (d : ℝ))) ≤ phiMax d := by
  sorry

end OMA.S_torquato_stillinger_exponential_sphere_packing_lower_bound
