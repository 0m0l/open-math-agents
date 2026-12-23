import Mathlib

/-!
# EFX and Pareto-optimal allocations for three types of indivisible goods

Source: https://arxiv.org/abs/2601.03438 (Open Question 1(b)), in the precise form of the community
proposal https://lefttosolve.com/p/efx-pareto-optimal-allocation-three-types-of-goods

Let n ≥ 1 be an integer, N = {1, …, n} a set of n agents and M = M₁ ⊔ M₂ ⊔ M₃ a finite multiset
of indivisible goods split into three homogeneous types c ∈ {1, 2, 3} with positive integer
multiplicities m₁, m₂, m₃ ≥ 1, where goods of the same type are indistinguishable to every agent.
Each agent i has a strictly positive additive valuation given by per-unit utilities
(v_{i,1}, v_{i,2}, v_{i,3}) ∈ ℝ_{>0}³: a sub-multiset S of M holding z_c goods of type c has value
v_i(S) = ∑_c v_{i,c} z_c.

A complete allocation X = (X_1, …, X_n) of M among N (pairwise disjoint sub-multisets with union M)
is represented by its multiplicity matrix x = (x_{i,c}) ∈ (ℤ_{≥0}³)ⁿ with ∑_i x_{i,c} = m_c for each
type c; agent i values the bundle of agent j at v_i(X_j) = ∑_r v_{i,r} x_{j,r}.
- X is envy-free up to any good (EFX) if v_i(X_i) ≥ v_i(X_j ∖ {g}) for all i, j ∈ N and every good
  g ∈ X_j; equivalently (as all v_{i,c} > 0), for all i, j ∈ N and every type c with x_{j,c} ≥ 1,
  ∑_r v_{i,r} x_{i,r} ≥ ∑_r v_{i,r} x_{j,r} - v_{i,c}.
- X is Pareto optimal (PO) if there is no complete allocation y = (y_{i,c}) ∈ (ℤ_{≥0}³)ⁿ with
  ∑_i y_{i,c} = m_c for each c such that ∑_r v_{i,r} y_{i,r} ≥ ∑_r v_{i,r} x_{i,r} for every i ∈ N
  and ∑_r v_{j,r} y_{j,r} > ∑_r v_{j,r} x_{j,r} for at least one j ∈ N.

Question: for every integer n ≥ 1, every triple (m₁, m₂, m₃) ∈ ℤ_{≥1}³ and every strictly positive
valuation matrix V = (v_{i,c}) ∈ ℝ_{>0}^{n×3}, does there exist a complete allocation x that is
simultaneously EFX and PO?

Conventions:
- The source asks a yes/no question and conjectures no answer (neither the paper nor the proposal).
  main states the affirmative: every such instance has an EFX and PO complete allocation. A disproof
  of main answers the question in the negative.
- Agents are indexed by Fin n = {0, …, n-1} and types by Fin 3 = {0, 1, 2}, in place of {1, …, n}
  and {1, 2, 3}.
- An allocation is its multiplicity matrix x : Fin n → Fin 3 → ℕ (agent i receives x i c goods of
  type c), as in the question; ℕ contains 0, so this is (ℤ_{≥0}³)ⁿ. Utilities are real numbers and
  every value is computed in ℝ through the cast ℕ → ℝ, so no truncated subtraction occurs.
- EFX is the source's type-count form (removing one good of type c from the bundle of j lowers its
  value for i by v_{i,c}), required for all i, j including i = j (trivial there), as in the source.
- PO compares x with every complete allocation y : Fin n → Fin 3 → ℕ with the same column sums m.
- The hypotheses 1 ≤ n, 1 ≤ m c for each c and 0 < v i c for all i, c are those of the source.
  Without 1 ≤ n the claim would fail at n = 0, as no agent could receive the goods.

Not stated here: the first part of Open Question 1 (existence of EFX allocations alone), its setting
(a) (utility matrices of rank 2), and the background results quoted in the proposal.

Credit: @cenyejinxi
-/

namespace OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

/-- The value `∑ r, v i r * z r` that agent `i` gives to a bundle holding `z r` goods of type
`r`. -/
noncomputable def bundleValue {n : ℕ} (v : Fin n → Fin 3 → ℝ) (i : Fin n) (z : Fin 3 → ℕ) : ℝ :=
  ∑ r, v i r * (z r : ℝ)

/-- `x` is a complete allocation: agent `i` receives `x i c` goods of type `c`, and all `m c` goods
of each type `c` are handed out. -/
def IsCompleteAllocation {n : ℕ} (m : Fin 3 → ℕ) (x : Fin n → Fin 3 → ℕ) : Prop :=
  ∀ c, ∑ i, x i c = m c

/-- EFX: for all agents `i`, `j` and every type `c` of which `j` holds at least one good, agent `i`
values its own bundle at least as much as the bundle of `j` with one good of type `c` removed. -/
def IsEFX {n : ℕ} (v : Fin n → Fin 3 → ℝ) (x : Fin n → Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin n, ∀ c : Fin 3, 1 ≤ x j c →
    bundleValue v i (x i) ≥ bundleValue v i (x j) - v i c

/-- Pareto optimality: no complete allocation `y` gives every agent at least the value of its bundle
under `x` and some agent strictly more. -/
def IsParetoOptimal {n : ℕ} (m : Fin 3 → ℕ) (v : Fin n → Fin 3 → ℝ) (x : Fin n → Fin 3 → ℕ) :
    Prop :=
  ¬ ∃ y : Fin n → Fin 3 → ℕ, IsCompleteAllocation m y ∧
    (∀ i, bundleValue v i (y i) ≥ bundleValue v i (x i)) ∧
    ∃ j, bundleValue v j (y j) > bundleValue v j (x j)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ m : Fin 3 → ℕ, (∀ c, 1 ≤ m c) →
        ∀ v : Fin n → Fin 3 → ℝ, (∀ i c, 0 < v i c) →
          ∃ x : Fin n → Fin 3 → ℕ,
            IsCompleteAllocation m x ∧ IsEFX v x ∧ IsParetoOptimal m v x := by
  sorry

end OMA.S_efx_pareto_optimal_allocation_three_types_of_goods
