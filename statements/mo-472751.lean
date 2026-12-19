import Mathlib

/-!
# Chronologically isomorphic causal spacetimes can have different dimensions

Source: https://mathoverflow.net/questions/472751

The witnesses are the flat Lorentzian quotients
`ℝ × ℝⁿ × (ℝ/ℤ)²` for `n = 0, 1`. On the cover use coordinates
`(t, w, u, v)` and the quadratic form
`(v - √2 u)² + ‖w‖² - 2 t u`. In the coordinates
`(t + u, t - u, v - √2 u, w)` its signature is Lorentzian, and
`t + u > 0` chooses the future cone. The integer translations in
`u, v` preserve both the form and the orientation and are the chart
transitions of the flat quotient. Paths are represented by their lifts,
with finitely many differentiable pieces, under the quotient covering.
-/

namespace OMA.S_mo_472751

open Set

abbrev TorusCircle := AddCircle (1 : ℝ)
abbrev Extra (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Cover (n : ℕ) := (ℝ × Extra n) × (ℝ × ℝ)
abbrev Spacetime (n : ℕ) := (ℝ × Extra n) × (TorusCircle × TorusCircle)

def project {n : ℕ} (x : Cover n) : Spacetime n :=
  (x.1, (x.2.1 : TorusCircle), (x.2.2 : TorusCircle))

noncomputable def quadratic {n : ℕ} (x : Cover n) : ℝ :=
  (x.2.2 - Real.sqrt 2 * x.2.1) ^ 2 + ‖x.1.2‖ ^ 2 - 2 * x.1.1 * x.2.1

def TimelikeVector {n : ℕ} (x : Cover n) : Prop :=
  0 < x.1.1 + x.2.1 ∧ quadratic x < 0

def CausalVector {n : ℕ} (x : Cover n) : Prop :=
  0 < x.1.1 + x.2.1 ∧ quadratic x ≤ 0

/-- A lifted curve on one differentiable piece with velocities in the specified cone. -/
def Segment {n : ℕ} (cone : Cover n → Prop) (a b : Cover n) : Prop :=
  ∃ γ : ℝ → Cover n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt γ v s ∧ cone v

/-- Concatenate a nonempty finite sequence of lifted segments. -/
def Reach {n : ℕ} (cone : Cover n → Prop) (a b : Spacetime n) : Prop :=
  ∃ x y : Cover n, project x = a ∧ project y = b ∧ Relation.TransGen (Segment cone) x y

def Chronological {n : ℕ} : Spacetime n → Spacetime n → Prop :=
  Reach TimelikeVector

def Causal {n : ℕ} : Prop :=
  ∀ x : Spacetime n, ¬ Reach CausalVector x x

/-- Two causal spacetimes of different manifold dimensions have isomorphic chronologies. -/
theorem main :
    Causal (n := 0) ∧ Causal (n := 1) ∧
    Nonempty (ChartedSpace (Cover 0) (Spacetime 0)) ∧
    Nonempty (ChartedSpace (Cover 1) (Spacetime 1)) ∧
    Module.finrank ℝ (Cover 0) ≠ Module.finrank ℝ (Cover 1) ∧
    ¬ Nonempty (Spacetime 0 ≃ₜ Spacetime 1) ∧
    ∃ f : Spacetime 0 ≃ Spacetime 1, ∀ x y, Chronological x y ↔ Chronological (f x) (f y) := by
  sorry

end OMA.S_mo_472751
