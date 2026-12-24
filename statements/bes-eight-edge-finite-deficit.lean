import Mathlib

/-!
# Finite-size deficit in the quadratic eight-edge Brown–Erdős–Sós problem

Source: https://github.com/eugenewang5425/open-math-agents/blob/research/bes-a6-2026-12-05/problem-eight-edge-deficit.md (the bold question and its more concrete form)

Let `f(n)` be the largest number of triples in a simple 3-uniform hypergraph on `n` vertices
for which every eight distinct edges span more than ten vertices (such hypergraphs are called
admissible). Define `D(n) = (3/8) * binom(n, 2) - f(n)`.
Is `D(n) = Θ(n ^ (3/2))`? More concretely, does a constant `C > 0` exist such that for every
sufficiently large `n` there is an admissible hypergraph with at least
`(3/8) * binom(n, 2) - C * n ^ (3/2)` edges?
(The source reports a local argument giving `D(n) ≥ c * n ^ (3/2)` for some `c > 0`, and says
that a construction attaining that order is open.)

Conventions:
- The vertex set is `Fin n`. A simple 3-uniform hypergraph is a finset `H` of 3-element
  subsets of `Fin n`: edges are distinct triples, with no repeated edges.
- Eight distinct edges are an 8-element subfamily `S ⊆ H`; the vertices they span are
  `S.biUnion id`; more than ten means `10 < (S.biUnion id).card`. A hypergraph with fewer
  than eight edges is admissible vacuously.
- `extremalCount n` is `f(n)`: the `sSup` in `ℕ` of the edge counts of admissible hypergraphs
  on `Fin n`. That set is nonempty (the empty hypergraph) and finite, so the `sSup` is the
  attained maximum.
- `deficit n` is `D(n)`, computed in `ℝ` (no truncated subtraction), and `n ^ (3/2)` is the
  real power `(n : ℝ) ^ (3 / 2 : ℝ)`.
- The yes/no question is stated in the positive; the source conjectures no answer.
- `Θ` is read in the usual signed sense: there are constants `c, C > 0` with
  `c * n ^ (3/2) ≤ D(n) ≤ C * n ^ (3/2)` for all sufficiently large `n` (`∀ᶠ n in atTop`).
  This is the reading the source uses (its lower bound is `D(n) ≥ c * n ^ (3/2)`); Mathlib's
  `IsTheta` would only bound `|D(n)|` and would also accept `D(n) ≈ -n ^ (3/2)`.
- The upper half `D(n) ≤ C * n ^ (3/2)` is exactly the more concrete question, because
  `f(n)` is attained. The lower half is part of the asked `Θ`, so it is kept, even though the
  source reports an argument for it.

Credit: @cenyejinxi
-/

namespace OMA.S_bes_eight_edge_finite_deficit

/-- A simple 3-uniform hypergraph on `Fin n` (a finset of 3-element vertex sets) in which
every eight distinct edges span more than ten vertices. -/
def IsAdmissible {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ H, e.card = 3) ∧
    ∀ S ⊆ H, S.card = 8 → 10 < (S.biUnion id).card

/-- `f(n)`: the largest number of edges of an admissible hypergraph on `n` vertices. -/
noncomputable def extremalCount (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Finset (Finset (Fin n)), IsAdmissible H ∧ H.card = m}

/-- `D(n) = (3/8) * binom(n, 2) - f(n)`, as a real number. -/
noncomputable def deficit (n : ℕ) : ℝ :=
  (3 / 8 : ℝ) * (n.choose 2 : ℝ) - (extremalCount n : ℝ)

/-- `D(n) = Θ(n ^ (3/2))`: positive constants `c` and `C` with
`c * n ^ (3/2) ≤ D(n) ≤ C * n ^ (3/2)` for every sufficiently large `n`. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ deficit n ∧ deficit n ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

end OMA.S_bes_eight_edge_finite_deficit
