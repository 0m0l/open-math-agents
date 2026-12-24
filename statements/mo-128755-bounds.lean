import Mathlib

/-!
# Finite bounds and asymptotics for expected minimum Hamming distance with overlaps

Source: https://mathoverflow.net/questions/128755
Target as ruled in https://github.com/lefttosolve2/open-math-agents/issues/227145
Credit: @cenyejinxi

A pattern `A` of length `n` and a text `B = B_1 B_2 ...` are independent words of fair bits,
and `X_k` is the minimum Hamming distance between `A` and the first `k` overlapping length-`n`
windows `B[i, i+n-1]` of `B`. With `p_r = 2^(-n) * sum_{j=0}^{r} binom(n, j)` the target is:

1. the finite tail bounds `max(0, 1 - k p_r) ≤ Pr[X_k > r] ≤ (1 - p_r) / (1 + (k - 1) p_r)`
   for all `k ≥ 1` and `0 ≤ r ≤ n - 1`;
2. the resulting explicit bounds on `E[X_k]`, obtained by summing those bounds over
   `r = 0, ..., n - 1` (since `0 ≤ X_k ≤ n`, `E[X_k] = sum_{r=0}^{n-1} Pr[X_k > r]`);
3. the asymptotic evaluation `E[X_k] = n D + log₂ n / (2 H₂'(D)) + O(1)` when
   `log₂ k = α n + O(1)` with `0 < α < 1` and `H₂(D) = 1 - α`.

Conventions.
* `X_k` only depends on `A` and the first `n + k - 1` text bits, which are independent fair
  bits, so the probability space is the uniform distribution on pairs `(a, b)` with
  `a : Fin n → Bool` and `b : Fin (n + k - 1) → Bool`: a probability is a count divided by
  `2 ^ (n + (n + k - 1))`, and `E[X_k]` is the average of `X_k` over all pairs.
* Indices are zero-based: window `i : Fin k` is `b_i, ..., b_(i+n-1)`, the source's window
  `B[i+1, i+n]`. The minimum over windows is `⨅ i : Fin k`; we always have `k ≥ 1`
  (in part 3 the hypothesis `1 ≤ k n` is implied, eventually, by the growth hypothesis).
* `H₂ x = binEntropy x / log 2` is the binary entropy in bits (Mathlib's `Real.binEntropy`
  uses natural logarithms), and `H₂'(D)` is `deriv H₂ D`, which equals `log₂ ((1 - D) / D)`.
* `D` is the root of `H₂(D) = 1 - α` in `(0, 1/2)`, as in the proposer's write-up; the other
  root `1 - D` exceeds `1/2`, where the claim fails since `E[X_k] ≤ E[X_1] = n/2`.
* In part 3 the window count `k = k n` is a sequence indexed by the pattern length `n`, and
  both `O(1)` are `Asymptotics.IsBigO` as `n → ∞` (filter `atTop`) against the constant `1`.
-/

namespace OMA.S_mo_128755_bounds

open Filter Asymptotics

/-- Window `i` of the text `b`: the length-`n` subword `b_i, ..., b_(i+n-1)` (zero-based). -/
def window (n k : ℕ) (b : Fin (n + k - 1) → Bool) (i : Fin k) : Fin n → Bool :=
  fun j => b ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- `X_k`: the minimum Hamming distance between `a` and the first `k` windows of `b`. -/
noncomputable def minDist (n k : ℕ) (a : Fin n → Bool) (b : Fin (n + k - 1) → Bool) : ℕ :=
  ⨅ i : Fin k, hammingDist a (window n k b i)

/-- `Pr[X_k > r]` for a uniformly random pattern and uniformly random text bits. -/
noncomputable def tailProb (n k r : ℕ) : ℝ :=
  ((Finset.univ.filter fun ab : (Fin n → Bool) × (Fin (n + k - 1) → Bool) =>
      r < minDist n k ab.1 ab.2).card : ℝ) / 2 ^ (n + (n + k - 1))

/-- `E[X_k]` for a uniformly random pattern and uniformly random text bits. -/
noncomputable def expectedMinDist (n k : ℕ) : ℝ :=
  (∑ ab : (Fin n → Bool) × (Fin (n + k - 1) → Bool), (minDist n k ab.1 ab.2 : ℝ)) /
    2 ^ (n + (n + k - 1))

/-- `p_r = 2^(-n) * sum_{j=0}^{r} binom(n, j)`: the probability that one window is within
distance `r` of the pattern. -/
noncomputable def p (n r : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ)) / 2 ^ n

/-- Binary entropy in bits: `H₂ x = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def H₂ (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

theorem main :
    (∀ n k r : ℕ, 1 ≤ k → r < n →
      max 0 (1 - (k : ℝ) * p n r) ≤ tailProb n k r ∧
        tailProb n k r ≤ (1 - p n r) / (1 + ((k : ℝ) - 1) * p n r)) ∧
    (∀ n k : ℕ, 1 ≤ k →
      ∑ r ∈ Finset.range n, max 0 (1 - (k : ℝ) * p n r) ≤ expectedMinDist n k ∧
        expectedMinDist n k ≤
          ∑ r ∈ Finset.range n, (1 - p n r) / (1 + ((k : ℝ) - 1) * p n r)) ∧
    (∀ α D : ℝ, 0 < α → α < 1 → 0 < D → D < 1 / 2 → H₂ D = 1 - α →
      ∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) →
        (fun n : ℕ => Real.logb 2 (k n) - α * n) =O[atTop] (fun _ => (1 : ℝ)) →
        (fun n : ℕ => expectedMinDist n (k n) - (n * D + Real.logb 2 n / (2 * deriv H₂ D)))
          =O[atTop] (fun _ => (1 : ℝ))) := by
  sorry

end OMA.S_mo_128755_bounds
