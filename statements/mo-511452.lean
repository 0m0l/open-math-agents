import Mathlib

/-!
# Large sublevel sets of planar Cantor percolation

Source: https://mathoverflow.net/questions/511452 (CC BY-SA 4.0)
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question asks for the asymptotic volume ratio of balls for the intrinsic
distance outside the square of a periodic fat Cantor set. We state a
qualitative refinement in dimension two. The limit exists and lies strictly
between the ratios supplied by the ℓ¹ and Euclidean ball comparisons,
which are 2/π and 1, respectively.
-/

namespace OMA.S_mo_511452

open Set Filter MeasureTheory
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Endpoint pairs of the surviving closed intervals at stage k. -/
def intervals (α : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(-1 / 2, 1 / 2)}
  | k + 1 => {p | ∃ q ∈ intervals α k,
      let m := (q.1 + q.2) / 2
      p = (q.1, m - α ^ (k + 1) / 2) ∨ p = (m + α ^ (k + 1) / 2, q.2)}

/-- The intersection of the surviving sets, extended periodically with period one. -/
def periodicCantor (α : ℝ) : Set ℝ :=
  {x | ∃ j : ℤ, ∀ k, ∃ p ∈ intervals α k, x - (j : ℝ) ∈ Icc p.1 p.2}

/-- The open complement of the Cartesian square of the periodic Cantor set. -/
def corridors (α : ℝ) : Set Plane :=
  {x | ∃ i : Fin 2, x i ∉ periodicCantor α}

/-- Intrinsic distance from the origin, defined by the infimum of rectifiable path lengths. -/
noncomputable def intrinsicRadius (α : ℝ) (x : Plane) : ℝ :=
  sInf {r | ∃ γ : ℝ → Plane,
    ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) (corridors α) ∧
    γ 0 = 0 ∧ γ 1 = x ∧ eVariationOn γ (Icc 0 1) < ⊤ ∧
    r = (eVariationOn γ (Icc 0 1)).toReal}

/-- The planar sublevel-set ratio has a limit strictly between the two comparison ratios. -/
theorem main :
    ∀ α : ℝ, 0 < α → α < 1 / 3 →
      ∃ (u : Plane → ℝ) (L : NNReal), LipschitzWith L u ∧
        EqOn u (intrinsicRadius α) (corridors α) ∧
        ∃ c : ℝ, 2 / Real.pi < c ∧ c < 1 ∧
          Tendsto (fun t : ℝ => (volume {x | u x ≤ t}).toReal /
            (volume (Metric.ball (0 : Plane) t)).toReal) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_511452
