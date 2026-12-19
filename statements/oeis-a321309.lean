import Mathlib

/-!
# OEIS A321309: Power series coefficients at `p = 1` of the Barak–Erdős DAG growth rate `C(p)`

Source: https://oeis.org/A321309 (lefttosolve: https://lefttosolve.com/p/oeis-a321309;
B. Mallein and S. Ramassamy, *Barak–Erdős graphs and the infinite-bin model*, Ann. Inst. H.
Poincaré Probab. Stat. 57 (2021), arXiv:1610.04043; S. Foss, T. Konstantopoulos, B. Mallein,
and S. Ramassamy, arXiv:2312.02884).

For `n : ℕ` and `p ∈ [0, 1]`, the Barak–Erdős (directed acyclic Erdős–Rényi) random graph on
`Fin n` includes each directed edge `(i, j)` with `i < j` independently with probability `p`.
Let `L_n(p)` be the length (number of edges) of the longest increasing path in this random DAG.
Its asymptotic linear growth rate is
  `C(p) = lim_{n → ∞} 𝔼[L_n(p)] / n`.

Mallein and Ramassamy proved that `C(p)` is analytic on `(0, 1]` with an integer power series
expansion around `p = 1`:
  `C(1 + x) = ∑_{n ≥ 0} a_n x^n`,   equivalently   `C(1 - q) = ∑_{n ≥ 0} a_n (-q)^n`
for small `q ≥ 0` (with radius of convergence at least `(√2 - 1) / 2` and at most `1`).
The sequence `(a_n)_{n ≥ 0}` is OEIS A321309:
  `1, 1, 1, 3, 7, 15, 29, 54, 102, 197, 375, ...`.

`main` formalizes the Mallein–Ramassamy conjecture recorded in OEIS A321309: that the
coefficients `a_n` of the power series expansion of `C(p)` at `p = 1` are nonnegative and
nondecreasing starting from index `2`.
-/

namespace OMA.S_oeis_a321309

/-- Directed edges `(i, j)` with `i < j` on the vertex set `Fin n`. -/
abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- The probability of a realization `g : Edge n → Bool` of the Barak–Erdős random DAG on `Fin n`
with independent edge probability `p`. -/
def graphProb (n : ℕ) (p : ℝ) (g : Edge n → Bool) : ℝ :=
  ∏ e : Edge n, if g e then p else 1 - p

/-- `HasIncreasingPath g k` holds if the DAG `g` contains a directed increasing path of `k` edges
(connecting `k + 1` strictly increasing vertices `f 0 < f 1 < ... < f k`). -/
def HasIncreasingPath {n : ℕ} (g : Edge n → Bool) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → Fin n,
    ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true

/-- The length (number of edges) of the longest increasing path in the DAG `g`. -/
noncomputable def longestPathLen {n : ℕ} (g : Edge n → Bool) : ℕ :=
  sSup { k : ℕ | HasIncreasingPath g k }

/-- The expected length `𝔼[L_n(p)]` of the longest increasing path in the Barak–Erdős random DAG
on `Fin n` with edge probability `p`. -/
noncomputable def expectedLongestPath (n : ℕ) (p : ℝ) : ℝ :=
  ∑ g : Edge n → Bool, graphProb n p g * (longestPathLen g : ℝ)

/-- The asymptotic growth rate `C(p) = lim_{n → ∞} 𝔼[L_n(p)] / n` of the length of the longest
increasing path in the Barak–Erdős random DAG with edge probability `p`. -/
noncomputable def growthRate (p : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => expectedLongestPath n p / (n : ℝ))

/-- The Mallein–Ramassamy conjecture from OEIS A321309: the power series expansion of `C(p)` at
`p = 1`, written `C(1 - q) = ∑_{n ≥ 0} a_n (-q)^n` for small `q ≥ 0`, has coefficients `a_n`
that are nonnegative and nondecreasing starting from index `2`. -/
theorem main :
    ∃ a : ℕ → ℝ,
      (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q ∈ Set.Ico (0 : ℝ) r,
        HasSum (fun n : ℕ => a n * (-q) ^ n) (growthRate (1 - q))) ∧
      (∀ n : ℕ, 0 ≤ a n) ∧
      (∀ n : ℕ, 2 ≤ n → a n ≤ a (n + 1)) := by
  sorry

end OMA.S_oeis_a321309
