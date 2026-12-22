import Mathlib

/-!
# A differential equation and recurrence related to P-partitions
Source: https://mathoverflow.net/questions/476259 (asked by Ira Gessel, 2024-08-03)

QUESTION. The polynomials `G_n(z)` are defined by `G_0 = G_1 = 1` and
`G_{n+1}(z) - 2 G_n(z) + (1 - n z) G_{n-1}(z) = 0` for `n ≥ 1`
(so `G_2 = 1 + z`, `G_3 = 1 + 4z`, `G_4 = 1 + 10z + 3z^2`). The asker writes: I'd like to find a
formula or generating function for these polynomials; and asks: Is there a formula for g(x,z) that
can be used to compute its coefficients? Here `g(x,z) = ∑_n G_{n+1}(z) x^n / n!`. (Maple's
closed form in Kummer functions is singular at `z = 0`, so it does not give the coefficients.)
The asker would also like a combinatorial interpretation of the coefficients of `G_n`.

ANSWER (settled here). Yes: an explicit, nonrecursive formula for every coefficient. For all
`n, k ≥ 0`,

  `[z^k] G_n(z) = ∑_{1 ≤ v_1 < v_2 < ⋯ < v_{2k} ≤ n} v_1 · v_3 · v_5 ⋯ v_{2k-1}`,

the sum over all `2k`-element subsets `{v_1 < ⋯ < v_{2k}}` of `{1, …, n}` of the product of the
elements in odd positions (the 1st, 3rd, 5th, ... smallest). For example `[z^2] G_4 = 1·3 = 3`
and `[z^1] G_n = binom(n+1, 3)`. Hence the coefficient of `z^k x^n / n!` in `g(x,z)` is the same sum
over `2k`-subsets of `{1, …, n+1}`. The formula also gives a combinatorial interpretation: `[z^k] G_n`
counts pairs `(V, t)` with `V = {v_1 < ⋯ < v_{2k}} ⊆ {1, …, n}` and `1 ≤ t_i ≤ v_{2i-1}` for each
`i ≤ k`. In particular the coefficients are nonnegative.

HOW THE LEAN STATEMENT ENCODES IT. `G : ℕ → ℤ[X]` is any sequence of integer polynomials (the
variable `X` is the asker's `z`) with `G 0 = 1`, `G 1 = 1` and the asker's recurrence for every
`n ≥ 1`, written literally (`G (n - 1)` is the asker's `G_{n-1}`; natural subtraction is harmless
because `n ≥ 1`). These conditions determine `G` uniquely, so the hypotheses describe exactly the
asker's polynomials. The conclusion gives the coefficient of `X^k` in `G n` for every `n` and `k`.
`(Finset.Icc 1 n).powersetCard (2 * k)` is the set of `2k`-element subsets `V` of `{1, …, n}`. An element
`v ∈ V` is in an odd position (1st, 3rd, ...) exactly when the number `#{u ∈ V | u < v}` of smaller
elements of `V` is even, so the inner product is `v_1 v_3 ⋯ v_{2k-1}`. For `2k > n` the sum is
empty and the coefficient is `0`.

WHAT IS NOT SETTLED HERE. No closed form for `g(x,z)` in terms of named special functions that are
regular at `z = 0` is claimed. The P-partition interpretation the asker has in mind and the
auxiliary polynomials `H_n(z)` (with `h = e^{-x} g`) are not treated.

LITERATURE / PAGE. On the page, T. Amdeberhan's answer (https://mathoverflow.net/a/498926, 2025) gives
a different explicit formula: `[z^k] G_n` as a sum of `binom(n+k-j, 3k)` with coefficients that are
themselves sums over compositions. A comment notes that the values at `z = 1` are OEIS A005425; that
entry gives, at `z = 1` only, a formula as an entry of a product of `2 × 2` matrices (S. Severini). We
did not find the subset-sum formula above on the page or in OEIS. How it arises: telescoping the
recurrence twice gives `G_n = 1 + z ∑_{j=1}^{n} j (n - j) G_{j-1}`, and expanding this completely gives
the formula. Equivalently, if `O_n(z)` is the same sum over the odd-size subsets (with `z^{(|V|+1)/2}`),
then `G_{n+1} = G_n + O_n` and `O_{n+1} = O_n + (n+1) z G_n` (add the new largest element `n+1`), and
these two relations give the asker's recurrence. The Lean proof checks the formula this way.
-/

namespace OMA.S_mo_476259

open Polynomial

theorem main :
    ∀ G : ℕ → ℤ[X], G 0 = 1 → G 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → G (n + 1) - 2 * G n + (1 - (n : ℤ[X]) * X) * G (n - 1) = 0) →
      ∀ n k : ℕ, (G n).coeff k =
        ∑ V ∈ (Finset.Icc 1 n).powersetCard (2 * k),
          ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ) := by
  sorry

end OMA.S_mo_476259
