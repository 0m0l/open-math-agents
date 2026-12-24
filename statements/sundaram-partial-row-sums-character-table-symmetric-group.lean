import Mathlib

/-!
# Sundaram's conjecture: are all reverse-lexicographic partial row sums of the character table of S_n nonnegative?

Source: https://arxiv.org/abs/1808.01416
Credit: @nlhoahiep

Conjecture, as the problem states it (Conjecture 1 of S. Sundaram, "On a positivity conjecture in
the character table of S_n", Electron. J. Combin. 26(1) (2019), P1.1): "For n ≥ 1 list the
partitions of n in increasing lexicographic order, comparing part sequences written in weakly
decreasing order and padded with zeros. Thus (1^n) comes first, then (2,1^{n−2}), then
(2,2,1^{n−4}), and so on, and (n) comes last; write ν ≤ μ for this order. For λ, ν ⊢ n let χ^λ(ν)
be the value of the irreducible character of the symmetric group S_n indexed by λ on a permutation
of cycle type ν. Define the partial row sums S_λ(μ) = ∑_{ν ⊢ n, ν ≤ μ} χ^λ(ν), where each
conjugacy class is counted once, with no class-size weights. Conjecture (Sundaram):
S_λ(μ) ≥ 0 for every n ≥ 1 and all λ, μ ⊢ n."

Conventions:
* Partitions of `n` are Mathlib's `Nat.Partition n`; `key ν` is the list of parts of `ν` in weakly
  decreasing order. For two partitions of the same `n`, neither key is a proper prefix of the
  other, so comparing keys with `List.Lex (· < ·)` is the lexicographic order on part sequences
  padded with zeros.
* Mathlib has no indexing of the irreducible characters of `S_n` by partitions, so `χ^λ(ν)` is
  given by the Frobenius character formula: with `x_0, …, x_{n-1}` variables,
  `a_δ = ∏_{i<j} (x_i − x_j)` and `p_ν = ∏_k (x_0^{ν_k} + ⋯ + x_{n-1}^{ν_k})`, `χ^λ(ν)` is the
  coefficient of `x_0^{λ_1+n−1} x_1^{λ_2+n−2} ⋯ x_{n-1}^{λ_n}` in `a_δ · p_ν` (λ padded with zeros
  to length `n`). This is the standard identity `p_ν = ∑_λ χ^λ(ν) s_λ` with Schur polynomials
  `s_λ = a_{λ+δ} / a_δ`; for `n ≤ 6` it reproduces the character tables (degrees, sign character).

`main` states the conjecture. Its negation (a negative partial row sum) disproves it.
-/

namespace OMA.S_sundaram_partial_row_sums_character_table_symmetric_group

open MvPolynomial

/-- The parts of a partition in weakly decreasing order. -/
def key {n : ℕ} (ν : Nat.Partition n) : List ℕ :=
  (ν.parts.sort (· ≤ ·)).reverse

/-- `ν ≤ μ` in the lexicographic order of part sequences (weakly decreasing, padded with zeros). -/
def LexLE {n : ℕ} (ν μ : Nat.Partition n) : Prop :=
  ν = μ ∨ List.Lex (· < ·) (key ν) (key μ)

/-- The Vandermonde product `a_δ = ∏_{i<j} (x_i − x_j)` in `n` variables. -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j)

/-- The power sum `p_k = x_0^k + ⋯ + x_{n-1}^k`. -/
noncomputable def powerSum (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, X i ^ k

/-- The exponent `λ + δ`: `x_i` gets exponent `λ_{i+1} + (n − 1 − i)`. -/
noncomputable def shiftedExp {n : ℕ} (la : Nat.Partition n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (key la).getD i 0 + (n - 1 - i)

/-- `χ^λ(ν)`, the irreducible character of `S_n` indexed by `λ` on cycle type `ν`
(Frobenius formula). -/
noncomputable def chi {n : ℕ} (la ν : Nat.Partition n) : ℤ :=
  coeff (shiftedExp la) (vandermonde n * (ν.parts.map (powerSum n)).prod)

open Classical in
/-- The partial row sum `S_λ(μ) = ∑_{ν ≤ μ} χ^λ(ν)`, each class counted once. -/
noncomputable def partialRowSum {n : ℕ} (la μ : Nat.Partition n) : ℤ :=
  ∑ ν ∈ Finset.univ.filter (fun ν => LexLE ν μ), chi la ν

/-- Sundaram's conjecture: every partial row sum is nonnegative. -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ la μ : Nat.Partition n, 0 ≤ partialRowSum la μ := by
  sorry

end OMA.S_sundaram_partial_row_sums_character_table_symmetric_group
