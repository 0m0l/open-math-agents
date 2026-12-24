import Mathlib

/-!
# The factor-two question for the asymmetric traveling salesman problem

Source: https://arxiv.org/abs/2611.18498
Problem specification: https://vaclavrozhon.github.io/TCS500/catalog.csv (TCS-6590)
Credit: @TheBeems

We use the degree-constrained subtour LP of problem 332 in TCS500.
Reference: Atlas500/GroupC/Algorithms.lean, TCS6590, at
b8c7c680650176a0e5b4a613c7f16a5b1df24065.
The paper gives context for the bound and uses a circulation formulation.

For n at least two a Hamiltonian cycle supplies a feasible flow. The
feasible set is compact since the constraints are closed and the entries
lie in [0,1]. Thus positivity on all feasible flows is equivalent to a
positive minimum. Comparing with each feasible flow is equivalent to
comparing with a minimizer. No algorithm for finding the tour is required.
-/

namespace OMA.S_atsp_subtour_factor_two

open scoped BigOperators

/-- Zero distances between distinct vertices are allowed in either direction. -/
def directedCosts {n : ℕ} (c : Fin n → Fin n → ℝ) : Prop :=
  (∀ u, c u u = 0) ∧
  (∀ u v, 0 ≤ c u v) ∧
  ∀ u v w, c u w ≤ c u v + c v w

/-- Unit degrees, no loops, and at least one unit leaving every proper
nonempty set of vertices. -/
def feasibleFlow {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, 0 ≤ x u v) ∧
  (∀ u, x u u = 0) ∧
  (∀ u, (∑ v, x u v) = 1) ∧
  (∀ v, (∑ u, x u v) = 1) ∧
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    1 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v

noncomputable def flowCost {n : ℕ} (c x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, c u v * x u v

/-- A permutation lists the vertices in visiting order. The final arc
returns from the last listed vertex to the first. -/
noncomputable def cycleCost {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ)
    (order : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, c (order i) (order ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)

theorem main (n : ℕ) (hn : 2 ≤ n) (c : Fin n → Fin n → ℝ)
    (hc : directedCosts c)
    (hpos : ∀ y : Fin n → Fin n → ℝ, feasibleFlow y → 0 < flowCost c y) :
    ∀ x : Fin n → Fin n → ℝ, feasibleFlow x →
      ∃ order : Equiv.Perm (Fin n),
        cycleCost (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hn) c order ≤
          2 * flowCost c x := by
  sorry

end OMA.S_atsp_subtour_factor_two
