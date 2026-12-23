import Mathlib

/-!
# Complexity of Highly Parallel Non-Smooth Convex Optimization

Source: https://arxiv.org/abs/1906.10655
Credit: @myonlinecode1988

Bubeck, Jiang, Lee, Li, Sidford (2019). Setting of the paper (Section 1): an algorithm optimizes
`f : ℝ^d → ℝ` by interacting with a gradient oracle (given a query `x ∈ ℝ^d` the oracle returns
`∇f(x)`); a parallel algorithm submits in parallel up to `Q ≥ 1` queries per round, the depth is
the number of rounds, and the highly parallel regime is `Q = poly(d)`. In the words of the paper:
`We focus on non-smooth convex optimization, that is we want to optimize a Lipschitz, convex
function f on the unit Euclidean ball.` Footnote 1 adds that the results carry over to the case
where `f` is non-differentiable and given by a sub-gradient oracle. The paper gives a randomized
method of depth `Õ(d^{1/3}/ε^{2/3})` (Theorem 4) and states, in Section 1.2, for `ε` in the
range `[d^{-1}, d^{-1/2}]`:

  Moreover we conjecture that the depth `d^{1/3}/ε^{2/3}` is in fact optimal for any `ε` in
  this range.

Formalization (standard reading of an oracle-complexity optimality claim):
* functions: `f : ℝ^d → ℝ` convex and `1`-Lipschitz, not necessarily differentiable (the
  non-smooth setting of the title; normalization `L = R = 1`, the problem is scale invariant);
* oracle: a sub-gradient oracle, i.e. any map `g` with `g x ∈ ∂f(x)` for every `x ∈ ℝ^d`,
  stated through the sub-gradient inequality `f x + ⟪g x, y - x⟫ ≤ f y` (Mathlib has no
  sub-differential); for differentiable `f` the only such map is `∇f`, so the paper's
  differentiable instances with the gradient oracle are included. As usual the algorithm must
  succeed whatever valid sub-gradient the oracle returns;
* a deterministic parallel algorithm with `Q` queries per round chooses the `Q` queries of
  each round from the answers of the previous rounds, and after `N` rounds outputs a point
  computed from all the answers; a randomized algorithm is a family of deterministic ones
  indexed by a random seed `ω` of a probability space;
* success: with probability at least `2/3` (the event being measurable) the output `x`
  lies in the closed unit ball and `f x ≤ f y + ε` for every `y` in the closed unit ball;
* optimal: an `Ω̃` lower bound, i.e. up to a constant and a polylogarithmic factor in `d`
  (which also covers `log (1/ε)`, as `ε ≥ 1/d`), for all large `d`, uniformly in `ε` in the
  range, and for every polynomial bound `Q ≤ d ^ c` on the number of queries per round
  (the constants may depend on `c`).
-/

namespace OMA.S_arxiv_1906_10655

open MeasureTheory

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A deterministic parallel first-order algorithm in `ℝ^d` with `Q` queries per round.
A history is the list (oldest first) of the answer blocks of the rounds played so far;
`query h` is the block of `Q` points queried in the next round, `output h` the returned point. -/
structure ParallelAlgorithm (d Q : ℕ) where
  query : List (Fin Q → E d) → Fin Q → E d
  output : List (Fin Q → E d) → E d

/-- The history of answers after `k` rounds when the oracle is `g`. -/
def ParallelAlgorithm.history {d Q : ℕ} (A : ParallelAlgorithm d Q) (g : E d → E d) :
    ℕ → List (Fin Q → E d)
  | 0 => []
  | k + 1 => A.history g k ++ [fun j => g (A.query (A.history g k) j)]

/-- The point returned after `N` rounds (depth `N`) when the oracle is `g`. -/
def ParallelAlgorithm.run {d Q : ℕ} (A : ParallelAlgorithm d Q) (g : E d → E d) (N : ℕ) :
    E d :=
  A.output (A.history g N)

/-- The admissible functions: convex and `1`-Lipschitz on `ℝ^d` (possibly non-smooth). -/
def Admissible {d : ℕ} (f : E d → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f

/-- `g` is a sub-gradient oracle for `f`: `g x` is a sub-gradient of `f` at every `x`. -/
def IsSubgradientOracle {d : ℕ} (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ x y : E d, f x + inner ℝ (g x) (y - x) ≤ f y

/-- `x` is an `ε`-approximate minimizer of `f` on the closed unit ball. -/
def IsApproxMin {d : ℕ} (f : E d → ℝ) (ε : ℝ) (x : E d) : Prop :=
  ‖x‖ ≤ 1 ∧ ∀ y : E d, ‖y‖ ≤ 1 → f x ≤ f y + ε

/-- The randomized algorithm `A` (seed `ω` drawn from `μ`) of depth `N` returns, for every
admissible `f` and every sub-gradient oracle `g` of `f`, an `ε`-approximate minimizer on the
unit ball with probability at least `2/3`. -/
def Solves {d Q : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ParallelAlgorithm d Q) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ f : E d → ℝ, ∀ g : E d → E d, Admissible f → IsSubgradientOracle f g →
    MeasurableSet {ω | IsApproxMin f ε ((A ω).run g N)} ∧
      (2 / 3 : ENNReal) ≤ μ {ω | IsApproxMin f ε ((A ω).run g N)}

/-- Conjecture (Bubeck, Jiang, Lee, Li, Sidford): with `poly(d)` sub-gradient queries per
round, the depth `d^{1/3}/ε^{2/3}` is optimal (up to polylogarithmic factors) for every
`ε ∈ [d^{-1}, d^{-1/2}]`. -/
theorem main :
    ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ ε : ℝ, 1 / (d : ℝ) ≤ ε → ε ≤ 1 / Real.sqrt d →
      ∀ Q N : ℕ, Q ≤ d ^ c →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ A : Ω → ParallelAlgorithm d Q, Solves μ A N ε →
        (d : ℝ) ^ ((1 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3) ≤ C * Real.log d ^ k * N := by
  sorry

end OMA.S_arxiv_1906_10655
