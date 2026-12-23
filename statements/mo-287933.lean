import Mathlib

/-!
# Stabbing disks in space, or: Galactic alignment

Source: https://mathoverflow.net/questions/287933 (Joseph O'Rourke, 7 December 2017).

Let `R > 1`, and consider `n` independent random unit-radius disks in `ℝ³`, where each disk has:
* its center `c` chosen uniformly at random in the closed ball `B̄(0, R) ⊂ ℝ³`, and
* its unit normal vector `u` chosen independently and uniformly at random on the unit 2-sphere
  `S² ⊂ ℝ³`.

A line `L` in `ℝ³` pierces a disk `D(c, u) = {x ∈ ℝ³ : ⟨x - c, u⟩ = 0 ∧ ‖x - c‖ ≤ 1}` if
`L ∩ D(c, u) ≠ ∅`. Let `M_n(R)` be the largest number of the `n` disks pierced by a single line
in `ℝ³`.

Question 1 of the MathOverflow post asks for the growth rate of the expected largest number of
piercings `𝔼[M_n(R)]` as `n → ∞` with `R > 1` fixed (conjecturing sublinear growth, with an update
noting a comment by YCor showing at least linear growth).

## Formalization notes

* `R3 := EuclideanSpace ℝ (Fin 3)` and `S2 := Metric.sphere (0 : R3) 1`.
* The uniform probability distribution on `B̄(0, R)` is normalized 3-dimensional Lebesgue measure
  `(volume (Metric.closedBall 0 R))⁻¹ • volume.restrict (Metric.closedBall 0 R)`.
* The uniform probability distribution on `S²` is normalized spherical surface measure
  `((volume : Measure R3).toSphere Set.univ)⁻¹ • (volume : Measure R3).toSphere`, which is the
  unique `O(3)`-invariant Borel probability measure on `S²`.
* A single random disk is drawn from the product measure `diskMeasure R`, and `n` i.i.d. random
  disks are drawn from `Measure.pi (fun _ : Fin n => diskMeasure R)`.
* Every line in `ℝ³` is parameterized as `{a + t • v.1 | t : ℝ}` with `a : R3` and `v : S2`.
* `theorem main` establishes the exact linear asymptotic growth rate: for every `R > 1`,
  `𝔼[M_n(R)] / n → p(R)` as `n → ∞`, where
  `p(R) = (6 / (π * R ^ 3)) * ∫ r in 0..1, r * √(R ^ 2 - r ^ 2) * arccos r`
  is the probability that a line through the origin pierces a single random disk, and satisfies
  `0 < p(R) < 1`.
-/

namespace OMA.S_mo_287933

open Filter MeasureTheory

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : R3) 1

/-- The closed unit-radius disk in `ℝ³` with center `c` and unit normal `u`. -/
def unitDisk (c : R3) (u : S2) : Set R3 :=
  {x : R3 | inner ℝ (x - c) u.1 = 0 ∧ ‖x - c‖ ≤ 1}

/-- The line through `a` with unit direction vector `v` pierces the disk `(c, u)` if they share
at least one point. -/
def linePierces (a : R3) (v : S2) (d : R3 × S2) : Prop :=
  ∃ t : ℝ, a + t • v.1 ∈ unitDisk d.1 d.2

/-- The number of disks in a collection `D` pierced by the line through `a` in direction `v`. -/
noncomputable def numPierced {n : ℕ} (D : Fin n → R3 × S2) (a : R3) (v : S2) : ℕ :=
  open Classical in
  (Finset.univ.filter fun i : Fin n => linePierces a v (D i)).card

/-- The maximum number of disks in `D` pierced by a single line in `ℝ³`. -/
noncomputable def maxPiercings {n : ℕ} (D : Fin n → R3 × S2) : ℕ :=
  sSup (Set.range fun p : R3 × S2 => numPierced D p.1 p.2)

/-- Uniform probability measure on the closed ball `B̄(0, R) ⊂ ℝ³`. -/
noncomputable def uniformBall (R : ℝ) : Measure R3 :=
  (volume (Metric.closedBall (0 : R3) R))⁻¹ • volume.restrict (Metric.closedBall (0 : R3) R)

/-- Uniform (`O(3)`-invariant) probability measure on the unit 2-sphere `S² ⊂ ℝ³`. -/
noncomputable def uniformSphere : Measure S2 :=
  ((volume : Measure R3).toSphere Set.univ)⁻¹ • (volume : Measure R3).toSphere

/-- Distribution of a single random unit disk with center uniform in `B̄(0, R)` and orientation
independently uniform on `S²`. -/
noncomputable def diskMeasure (R : ℝ) : Measure (R3 × S2) :=
  (uniformBall R).prod uniformSphere

/-- Distribution of `n` i.i.d. random unit disks in `B̄(0, R)`. -/
noncomputable def disksMeasure (R : ℝ) (n : ℕ) : Measure (Fin n → R3 × S2) :=
  Measure.pi fun _ : Fin n => diskMeasure R

/-- Expected maximum number of piercings of `n` i.i.d. random unit disks in `B̄(0, R)`. -/
noncomputable def expectedMaxPiercings (R : ℝ) (n : ℕ) : ℝ :=
  ∫ D, (maxPiercings D : ℝ) ∂(disksMeasure R n)

/-- The limiting linear growth constant `p(R) = (6 / (π R³)) ∫₀¹ r √(R² - r²) arccos(r) dr`,
equal to the probability that a line through the origin pierces a single random disk. -/
noncomputable def limitingRate (R : ℝ) : ℝ :=
  (6 / (Real.pi * R ^ 3)) * ∫ r in (0 : ℝ)..1, r * Real.sqrt (R ^ 2 - r ^ 2) * Real.arccos r

theorem main :
    ∀ R : ℝ, 1 < R →
      0 < limitingRate R ∧
      limitingRate R < 1 ∧
      Tendsto (fun n : ℕ => expectedMaxPiercings R n / (n : ℝ))
        atTop (nhds (limitingRate R)) := by
  sorry

end OMA.S_mo_287933
