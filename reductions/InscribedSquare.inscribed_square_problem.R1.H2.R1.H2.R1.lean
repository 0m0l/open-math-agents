import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1
import Mathlib

/-!
# Smooth approximation and lattice rounding for the null-trace grid statement

The leaf `R1.H2.R1.H2` asks, for a normalized Jordan curve of zero area, for lattice squares of
uniformly positive side on arbitrarily fine grids whose vertices lie within four mesh widths of
the curve. This reduction splits it into:

1. `H1` (lattice rounding): for any planar set `S`, if for every `ε > 0` there is a square of side
   at least a fixed `ρ > 0` whose four vertices are `ε`-close to `S`, then for every sufficiently
   fine grid (mesh `h = 1 / (m + 1)`) one gets an integer square of side at least `1 / (K + 1)`
   whose four vertices are within `4 h` of `S`.
2. `H2` (non-degenerate squares of smooth approximants): a normalized null Jordan curve `γ` admits
   a positive `ρ` such that, for every `ε > 0`, some C-infinity smooth embedding `α` uniformly
   `ε`-close to `γ` (same parameter) carries an inscribed square of side length at least `ρ`.

Smooth Jordan curves always carry inscribed squares; `H2` is the classical statement that along a
suitable smooth approximation these squares do not shrink to a point. `main` transports the
vertices of the smooth squares to the trace of `γ` and applies the rounding statement.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1

open MeasureTheory Manifold Set Topology
open scoped ContDiff EuclideanGeometry

/-- Lattice rounding: uniformly non-degenerate approximate squares near a set `S` yield, on
every fine enough grid, an integer square of uniformly positive side whose vertices lie within
four mesh widths of `S`. -/
def H1 : Prop :=
  ∀ (S : Set ℝ²) (ρ : ℝ), 0 < ρ →
    (∀ ε : ℝ, 0 < ε → ∃ a b : ℝ², ρ ≤ ‖b‖ ∧
      (∃ y ∈ S, dist a y ≤ ε) ∧ (∃ y ∈ S, dist (a + b) y ≤ ε) ∧
      (∃ y ∈ S, dist (a + b + !₂[-b 1, b 0]) y ≤ ε) ∧
      (∃ y ∈ S, dist (a + !₂[-b 1, b 0]) y ≤ ε)) →
    ∃ K : ℕ, ∀ N : ℕ, ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
      4 * h ≤ 1 / ((N : ℝ) + 1) ∧ 1 / ((K : ℝ) + 1) ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ y ∈ S, dist (z k) y ≤ 4 * h

/-- Non-degenerate inscribed squares along a smooth uniform approximation: a normalized
null Jordan curve has C-infinity smooth embeddings arbitrarily close to it (pointwise in the
parameter) whose traces carry inscribed squares of side length at least a fixed `ρ > 0`. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ α : Circle → ℝ², IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α ∧
        (∀ s : Circle, dist (α s) (γ s) ≤ ε) ∧
        ∃ a b : ℝ², ρ ≤ ‖b‖ ∧ a ∈ Set.range α ∧ a + b ∈ Set.range α ∧
          a + b + !₂[-b 1, b 0] ∈ Set.range α ∧ a + !₂[-b 1, b 0] ∈ Set.range α

/-- A point of the trace of `α` is within `ε` of the trace of `γ` when `α` is uniformly
`ε`-close to `γ`. -/
theorem near_trace (α γ : Circle → ℝ²) (ε : ℝ) (hclose : ∀ s, dist (α s) (γ s) ≤ ε)
    (x : ℝ²) (hx : x ∈ Set.range α) : ∃ y ∈ Set.range γ, dist x y ≤ ε := by
  obtain ⟨s, rfl⟩ := hx
  exact ⟨γ s, Set.mem_range_self s, hclose s⟩

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H2 := by
  intro round smooth γ hγ hnull h0 hdist
  obtain ⟨ρ, hρ, happrox⟩ := smooth γ hγ hnull h0 hdist
  obtain ⟨K, hK⟩ := round (Set.range γ) ρ hρ (fun ε hε => by
    obtain ⟨α, -, hclose, a, b, hb, h₀, h₁, h₂, h₃⟩ := happrox ε hε
    exact ⟨a, b, hb, near_trace α γ ε hclose _ h₀, near_trace α γ ε hclose _ h₁,
      near_trace α γ ε hclose _ h₂, near_trace α γ ε hclose _ h₃⟩)
  refine ⟨K, fun N => ?_⟩
  obtain ⟨m, i, j, u, v, hmesh, hside, hnear⟩ := hK N
  refine ⟨m, i, j, u, v, hmesh, hside, fun k => ?_⟩
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ := hnear k
  exact ⟨t, hy⟩

end OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1
