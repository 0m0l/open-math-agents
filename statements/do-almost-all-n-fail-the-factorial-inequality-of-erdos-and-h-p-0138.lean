import Mathlib

/-!
# Do almost all n fail the factorial inequality of Erdős and Hall (Erdős problem 394)?

Source: https://lefttosolve.com/p/do-almost-all-n-fail-the-factorial-inequality-of-erdos-and-h-p-0138
(the Question of this community proposal). It is related to the last question of Erdős and Hall
quoted on https://www.erdosproblems.com/394, and it is also raised in
https://doi.org/10.5281/zenodo.25569132 (Section 4).

For integers `N, k ≥ 1`, let `t_k(N)` be the least integer `m ≥ 1` such that `N` divides
`m(m+1)⋯(m+k-1)`. Let `F` be the set of integers `n ≥ 3` for which there is an integer `k` with
`2 ≤ k < n` and `t_k(n!) ≥ t_{k-1}(n!) - 1`. (Since `t_k(n!) ≤ t_{k-1}(n!) - 1` always holds for
`2 ≤ k < n`, this means equality.) Question: does `F` have natural density 1, that is,
`lim_{x → ∞} |F ∩ [1, x]| / x = 1`?

Conventions:
- `main` states the positive answer, which the proposer expects (on heuristic grounds only). A
  disproof shows that `F` does not have natural density 1.
- `n`, `k`, `m`, `N` are natural numbers. `t k N` is `sInf` of the set of `m ≥ 1` with
  `N ∣ ∏ i ∈ Finset.range k, (m + i)`, the product `m(m+1)⋯(m+k-1)`. It is only used with
  `N = n! ≥ 1` and `k ≥ 1`, where `m = N` lies in the set, so `sInf` is its least element.
- `k - 1` is exact since `k ≥ 2`. Truncated subtraction in `t (k - 1) n! - 1` changes nothing:
  `t (k - 1) n! ≥ 1`, and in `ℕ` the inequality `a ≥ b - 1` is equivalent to `a + 1 ≥ b` anyway.
- `F` is defined with `≥`, as in the source, not with the equality that the remark derives.
- `x` is real and tends to `+∞` (`Filter.atTop`). The integers in `[1, x]` are
  `Set.Icc 1 ⌊x⌋₊`, and `|F ∩ [1, x]|` is `Set.ncard` of that finite set. Letting `x` run
  through the natural numbers instead gives an equivalent statement.

Not stated here: the remark itself (that `t_k(n!) ≤ t_{k-1}(n!) - 1` for `2 ≤ k < n`), the
lower bounds for the density quoted by the proposer, and the different question of Erdős and
Hall whether infinitely many `n` lie outside `F`.

Credit: @cenyejinxi
-/

namespace OMA.S_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138

/-- `t k N`: the least integer `m ≥ 1` such that `N` divides `m(m+1)⋯(m+k-1)`. -/
noncomputable def t (k N : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ N ∣ ∏ i ∈ Finset.range k, (m + i)}

/-- The integers `n ≥ 3` with `t_k(n!) ≥ t_{k-1}(n!) - 1` for some `k` with `2 ≤ k < n`. -/
def F : Set ℕ :=
  {n | 3 ≤ n ∧ ∃ k, 2 ≤ k ∧ k < n ∧ t k n.factorial ≥ t (k - 1) n.factorial - 1}

theorem main :
    Filter.Tendsto (fun x : ℝ => ((F ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / x)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138
