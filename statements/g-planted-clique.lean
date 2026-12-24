import Mathlib

/-!
# Planted clique conjecture

Source: M. Jerrum, Large cliques elude the Metropolis process, Random Structures Algorithms 3
(1992); L. Kučera, Expected complexity of graph partitioning problems, Discrete Appl. Math. 57
(1995); B. Barak, S. Hopkins, J. Kelner, P. Kothari, A. Moitra and A. Potechin, A nearly tight
sum-of-squares lower bound for the planted clique problem, SIAM J. Comput. 48 (2019).
Problem: https://lefttosolve.com/cs/p/g-planted-clique
Credit: @nlhoahiep

Planted clique conjecture: no polynomial-time algorithm distinguishes `G(n, 1/2)` from `G(n, 1/2)`
with a planted clique of size `n^{1/2-δ}`.

Conventions:
* A graph on `{0, …, n-1}` is given by one bit for each pair `i < j` (`true` = edge), written as a
  bit string row by row (`(0,1), (0,2), …, (0,n-1), (1,2), …`). `G(n, 1/2)` is the uniform
  distribution on these bit vectors. The planted distribution draws `G` from `G(n, 1/2)` and,
  independently, a uniformly random set `S` of `k = ⌊n^{1/2-δ}⌋` vertices, and adds all edges
  inside `S`.
* A randomized polynomial-time test is a deterministic polynomial-time map
  `A : List Bool → Bool` (Mathlib's `Turing.TM2ComputableInPolyTime`, finite stack alphabets)
  together with a polynomial `R`; on a graph it reads the graph's bit string followed by
  `R(n)` uniformly random bits.
* The test distinguishes the two distributions when, for all large `n`, its acceptance
  probabilities on them differ by at least `1/3`.
* `main` states that for every `δ > 0` no randomized polynomial-time test distinguishes them. Its
  negation answers the question too.
-/

namespace OMA.S_g_planted_clique

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- The vertex pairs `i < j`: the possible edges. -/
abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A graph as a bit string, row by row. -/
def encode {n : ℕ} (e : Pairs n → Bool) : List Bool :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if h : i < j then some (e ⟨(i, j), h⟩) else none

/-- The graph `e` with all edges inside `S` added. -/
def plant {n : ℕ} (S : Finset (Fin n)) (e : Pairs n → Bool) : Pairs n → Bool :=
  fun p => e p || (p.1.1 ∈ S && p.1.2 ∈ S)

/-- The probability that `P` holds for a uniformly random element of a finite type. -/
noncomputable def prob {α : Type} [Fintype α] (P : α → Bool) : ℝ :=
  ((Finset.univ.filter fun a => P a = true).card : ℝ) / Fintype.card α

/-- Acceptance probability of the test on `G(n, 1/2)`. -/
noncomputable def pNull (A : List Bool → Bool) (R : Polynomial ℕ) (n : ℕ) : ℝ :=
  prob fun x : (Pairs n → Bool) × (Fin (R.eval n) → Bool) => A (encode x.1 ++ List.ofFn x.2)

/-- Acceptance probability of the test on `G(n, 1/2)` with a planted clique of size `k`. -/
noncomputable def pPlanted (A : List Bool → Bool) (R : Polynomial ℕ) (n k : ℕ) : ℝ :=
  prob fun x : {S : Finset (Fin n) // S.card = k} × (Pairs n → Bool) × (Fin (R.eval n) → Bool) =>
    A (encode (plant x.1.1 x.2.1) ++ List.ofFn x.2.2)

/-- For every `δ > 0`, no randomized polynomial-time test distinguishes `G(n, 1/2)` from
`G(n, 1/2)` with a planted clique of size `⌊n^{1/2-δ}⌋` (with advantage `1/3` for all large `n`).
(A proof of the negation answers the question too.) -/
theorem main : ∀ δ : ℝ, 0 < δ → ∀ (A : List Bool → Bool) (R : Polynomial ℕ), PolyTimeBool A →
    ¬ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 / 3 ≤ |pPlanted A R n ⌊(n : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ - pNull A R n| := by
  sorry

end OMA.S_g_planted_clique
