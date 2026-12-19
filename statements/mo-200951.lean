import Mathlib

/-!
# Nekrasov–Okounkov hook length formula, as printed

Source: https://mathoverflow.net/questions/200951 (question body).
Credit: @yhay81

The question body quotes the Nekrasov–Okounkov hook length formula (from G.-N. Han's paper) as
`∏_{n ≥ 1} (1 - x^n)^(β-1) = ∑_n ∑_{λ ⊢ n} ∑_{v ∈ H(λ)} (1 - β / h_v²) x^{|λ|}`,
with a *sum* over the cells `v` of the Young diagram of `λ` and `h_v` the hook length of `v`.
This file states that identity as printed, coefficient by coefficient, for every natural
`β ≥ 1` (then `(1 - x^k)^(β-1)` is a polynomial): for every `n`, the coefficient of `x^n` in
`∏_{k=1}^{n} (1 - x^k)^(β-1)` (the factors with `k > n` do not change it) equals
`∑_{λ ⊢ n} ∑_{v ∈ λ} (1 - β / h_v²)` in `ℚ`. The only comment on the question points out that
the formula has a product, not a sum, over the cells.

Conventions: a partition `λ ⊢ n` is a `Nat.Partition n`; its parts sorted in decreasing order
`λ₀ ≥ λ₁ ≥ …` give the rows of the Young diagram; the cell `(i, j)` (row `i`, column `j`,
both from `0`) lies in the diagram when `j < λᵢ`; its hook length is
`(λᵢ - j) + (λ'ⱼ - i) - 1`, where `λ'ⱼ` is the number of parts larger than `j`.

Not stated here: the corrected formula (with a product over the cells), the special cases the
body lists (pentagonal theorem, Jacobi, Ramanujan `τ`), and the questions asked (congruences of
`τ`, modularity).
-/

namespace OMA.S_mo_200951

/-- `λ'ⱼ`: the number of rows of length larger than `j`. -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter fun a => j < a).length

/-- The hook length of the cell `(i, j)` of the diagram with rows `l`. -/
def hook (l : List ℕ) (i j : ℕ) : ℕ := (l.getD i 0 - j) + (colLen l j - i) - 1

/-- `∑_{v ∈ λ} (1 - β / h_v²)` for the diagram with rows `l` (sorted decreasingly). -/
def cellSum (β : ℚ) (l : List ℕ) : ℚ :=
  ∑ i ∈ Finset.range l.length, ∑ j ∈ Finset.range (l.getD i 0),
    (1 - β / ((hook l i j : ℚ) ^ 2))

/-- The printed hook length formula, coefficient of `x^n`, for natural `β ≥ 1`. -/
theorem main :
    ∀ β n : ℕ, 1 ≤ β →
      (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (β - 1)).coeff n =
        ∑ p : Nat.Partition n, cellSum β (p.parts.sort (fun a b => b ≤ a)) := by
  sorry

end OMA.S_mo_200951
