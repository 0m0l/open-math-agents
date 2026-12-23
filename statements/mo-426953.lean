import Mathlib

/-!
# Interpreting the dual variables of a minimum cost flow (potentials, complementary slackness)
Source: https://mathoverflow.net/questions/426953

The asker writes the min cost flow LP (flow of size `b` from `s` to `t`, costs `c`, capacities `q`)
and its dual in the reduced form
`max_pi  sum_{ij} min(0, c_ij - pi_i + pi_j) q_ij + b (pi_s - pi_t)`,
and asks whether the dual variables (potentials) have a meaningful interpretation.

The precise claim below is the full duality and optimality theory of this pair of programs:
* `dualObj` is the asker's reduced dual objective (written with the asker's sign conventions);
* weak duality: every dual value is a lower bound for the cost of every feasible flow;
* a feasible flow is a minimum cost flow iff there are potentials `pi` for which every arc with
  positive reduced cost `c_ij - pi_i + pi_j` carries no flow and every arc with negative reduced
  cost is saturated (so the potentials are node prices certifying optimality, exactly as the cut
  certifies optimality for maximum flow);
* equivalently, a feasible flow is optimal iff some potential attains the dual value equal to the
  cost of the flow (strong duality with attainment of the dual optimum).
These are classical LP/network flow facts; they answer the asker's request for an interpretation.
-/

namespace OMA.S_mo_426953

/-- Feasible flows of value `b` from `s` to `t`: `0 ≤ f ≤ q` and out-flow minus in-flow is `b` at
`s`, `-b` at `t`, and `0` elsewhere. -/
def Feasible {V : Type} [Fintype V] [DecidableEq V] (s t : V) (b : ℝ) (q f : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j ∧ f i j ≤ q i j) ∧
  ∀ k, ((∑ j, f k j) - ∑ i, f i k) = if k = s then b else if k = t then -b else 0

/-- Cost of a flow. -/
def cost {V : Type} [Fintype V] (c f : V → V → ℝ) : ℝ := ∑ i, ∑ j, f i j * c i j

/-- The reduced dual objective of the asker. -/
def dualObj {V : Type} [Fintype V] (s t : V) (b : ℝ) (c q : V → V → ℝ) (π : V → ℝ) : ℝ :=
  (∑ i, ∑ j, min 0 (c i j - π i + π j) * q i j) + b * (π s - π t)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (s t : V), s ≠ t → ∀ (b : ℝ)
    (c q : V → V → ℝ),
    (∀ (f : V → V → ℝ) (π : V → ℝ), Feasible s t b q f → dualObj s t b c q π ≤ cost c f) ∧
    (∀ f : V → V → ℝ, Feasible s t b q f →
      ((∀ g, Feasible s t b q g → cost c f ≤ cost c g) ↔
        ∃ π : V → ℝ, (∀ i j, 0 < c i j - π i + π j → f i j = 0) ∧
          (∀ i j, c i j - π i + π j < 0 → f i j = q i j))) ∧
    (∀ f : V → V → ℝ, Feasible s t b q f →
      ((∀ g, Feasible s t b q g → cost c f ≤ cost c g) ↔
        ∃ π : V → ℝ, dualObj s t b c q π = cost c f)) := by
  sorry

end OMA.S_mo_426953
