import Mathlib

/-!
# Probability that five random unit disks fit in a disk of radius 3

Source: https://mathoverflow.net/questions/499508
Credit: @V-Moscarda

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The source problem

In "Ten Digit Problems" (*An Invitation to Mathematics: From Competitions to Research*, Springer,
2011, pages 119-136), Lloyd Trefethen puts disks of unit radius randomly inside a disk of radius 3,
"subject only to the constraint that they not overlap any previous disk". He observes that at least
three disks will always fit, asks for the probability `p` that five disks will fit, and estimates
`p ≈ 0.053`. The MathOverflow question (Timothy Chow) asks for `p` to ten decimal places.

## Modelling choices (standard reading, recorded for the reviewer)

* The plane is `EuclideanSpace ℝ (Fin 2)`. A unit disk lies inside the disk of radius `3` exactly
  when its centre lies in the closed disk `C` of radius `2`; two unit disks fail to overlap in their
  interiors exactly when their centres are at distance `≥ 2`. The MathOverflow answer uses the same
  reduction ("placing points in a radius 2 circle such that no point is contained in a radius 2 disk
  centered in another point").
* The process is sequential and conditional: the first centre is uniform on `C`; each later centre
  is uniform on the region `feasible` left by the previous centres (`C` minus the open radius-2
  disks about them). This is the reading forced by the source's own observation that "at least three
  disks will always fit": under the alternative reading (draw each centre uniformly from all of `C`
  and stop at the first overlap), a first centre near the origin leaves the second centre a
  probability-zero event, contradicting "always fit".
* Failure of the process is exactly the event that the feasible region has measure zero: `cond volume`
  of a null set is the zero measure, so the iterated integral below contributes `0` there, which is
  the semantics of "the next disk cannot be placed".
* "Five disks fit" means the feasible region after four centres is nonempty: some `c₅ ∈ C` lies at
  distance `≥ 2` from all four. As a set of quadruples this is the projection of a closed subset of
  the compact `C⁵`, hence compact and Borel, so the indicator below is measurable and its integral
  is the true probability (not the vacuous `0` Lean assigns to non-measurable integrands).
* The source asks for the value of `p` and gives the estimate `p ≈ 0.053` without a stated precision;
  following the rule "state existence/bounds as asked", `main` asserts that `p` is a genuine
  probability strictly between `0` and `1`. The estimate `p ≈ 0.053` is recorded here but not
  asserted, since the source does not state its precision.
-/

namespace OMA.S_mo_499508

open MeasureTheory Set

open scoped Classical

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The admissible region for the centre of a unit disk inside the disk of radius `3`: the closed
disk of radius `2`. -/
def C : Set E := Metric.closedBall 0 2

/-- The feasible region for the next centre, given the centres already placed: the points of `C` at
distance `≥ 2` from every previous centre. -/
def feasible (prev : List E) : Set E :=
  C \ ⋃ c ∈ prev, Metric.ball c 2

/-- The event that a fifth disk still fits after the four centres `c`: some point of `C` lies at
distance `≥ 2` from all of them. -/
def fits5 (c : Fin 4 → E) : Prop :=
  ∃ c₅ ∈ C, ∀ i : Fin 4, (2 : ℝ) ≤ dist (c i) c₅

/-- The probability that five disks fit: the first centre is uniform on `C`, each later centre is
uniform on the region left feasible by the previous ones, and the event is that a fifth centre is
still feasible. -/
noncomputable def p : ℝ :=
  ∫ c₁ : E,
    ∫ c₂ : E,
      ∫ c₃ : E,
        ∫ c₄ : E,
          (if fits5 ![c₁, c₂, c₃, c₄] then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.cond volume (feasible [c₁, c₂, c₃]))
      ∂(ProbabilityTheory.cond volume (feasible [c₁, c₂]))
    ∂(ProbabilityTheory.cond volume (feasible [c₁]))
  ∂(ProbabilityTheory.cond volume C)

/-- **MathOverflow 499508.** The probability that five unit disks fit inside a disk of radius `3`
under Trefethen's sequential random placement is a genuine probability, strictly between `0` and
`1`. -/
theorem main : 0 < p ∧ p < 1 := by
  sorry

end OMA.S_mo_499508
