import Mathlib

/-!
# The shifted Hankel determinants of Stern's diatomic sequence vanish only at n = 4

Source: https://arxiv.org/abs/2612.26228 (Conjecture 5.1, latest revision v3)

Guo-Niu Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence.
Stern's diatomic sequence `(s(n))_{n ≥ 0}` is defined by `s(0) = 0`, `s(1) = 1`,
`s(2n) = s(n)` and `s(2n+1) = s(n) + s(n+1)` for `n ≥ 1`, so that
`(s(n)) = (0, 1, 1, 2, 1, 3, 2, 3, 1, 4, …)` (OEIS A002487). For a power series
`F(x) = ∑ f_k x^k` the Hankel determinants are `H_n(F) = det (f_{i+j})_{0 ≤ i,j ≤ n-1}`.
For the shifted series `G(x) = S(x)/x = ∑_{n ≥ 0} s(n+1) x^n`, where `S(x) = ∑ s(n) x^n`,
this gives the shifted Hankel determinants `H_n(G) = det (s(i+j+1))_{0 ≤ i,j ≤ n-1}` (written
`D_n` on the problem page), whose first values are
`H_1(G), …, H_10(G) = 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816`.

Conjecture 5.1. Let `(s(n))_{n ≥ 0}` be Stern's diatomic sequence. For every `n ≥ 1` with
`n ≠ 4`, the shifted Hankel determinant `det (s(i+j+1))_{0 ≤ i,j ≤ n-1}` is nonzero.

Conventions:
- `stern n` is the source's `s(n)`, with values in `ℕ` (all terms are nonnegative). The
  recurrences are applied to every index `n + 2 ≥ 2`, split by parity: an even index `2m`
  gives `s(m)` and an odd index `2m+1` gives `s(m) + s(m+1)`, with `m ≥ 1` in both cases,
  exactly the source's equations for `m ≥ 1`. This is the same definition as the merged
  statement `statements/oeis-a002487.lean`.
- The `n × n` matrix is indexed by `Fin n`, so `i` and `j` run over `0, …, n-1` as in
  `0 ≤ i,j ≤ n-1`; its `(i, j)` entry is `s(i+j+1)`, with the indices added in `ℕ`, cast
  to `ℤ`. The determinant is Mathlib's `Matrix.det` over `ℤ`. Whether an integer
  determinant is zero does not depend on the ring it is computed in (`ℤ` embeds in `ℚ`, `ℝ`).
- `n` ranges over `ℕ` with the source's hypotheses `1 ≤ n` and `n ≠ 4`.
- The source conjectures nonvanishing, so `main` states that the determinant is nonzero
  (a proof of `main` confirms the conjecture, a disproof exhibits some `n ≥ 1`, `n ≠ 4`,
  with a vanishing determinant).

Not stated here: the computed value `H_4(G) = 0`, which the source records but which is not
part of the conjecture, so `main` is the one-way statement of Conjecture 5.1 and not an
equivalence; the generalisation Conjecture 5.2 (shift `ℓ = 2^a`, vanishing exactly at
`n = 3 · 2^a + 1`); and Conjecture 5.3 on the Stern-like sequence.

Credit: @cenyejinxi
-/

namespace OMA.S_stern_shifted_hankel_determinants_nonvanishing

/-- Stern's diatomic sequence (OEIS A002487): `s(0) = 0`, `s(1) = 1`, `s(2m) = s(m)`,
`s(2m+1) = s(m) + s(m+1)`. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- Conjecture 5.1 of Han (arXiv:2612.26228): for every `n ≥ 1` with `n ≠ 4`, the shifted
Hankel determinant `det (s(i+j+1))_{0 ≤ i,j ≤ n-1}` of Stern's diatomic sequence is nonzero. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≠ 4 →
      (Matrix.of fun i j : Fin n => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0 := by
  sorry

end OMA.S_stern_shifted_hankel_determinants_nonvanishing
