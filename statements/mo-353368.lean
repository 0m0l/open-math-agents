import Mathlib

/-!
# The extra simple fusion ring of rank 5 and multiplicity one

Source: https://mathoverflow.net/questions/353368 (no answers), question body: "A brute-force
classification of simple fusion rings of rank `≤ 6` and multiplicity one provides exactly one
extra of rank 5 (it has type `[[1,1],[α,3],[β,1]]` with `α = 1+√2` and `β = α+1`)", given by its
five fusion matrices.

Conventions. The basis is `b₀, …, b₄` (`Fin 5`) and `N i j k` is the multiplicity of `b_k` in
`b_i b_j`, i.e. entry `(j, k)` of the `i`-th matrix of the question (`N` below, copied from the
question). A fusion ring here is checked through the conditions: associativity
`∑_m N_{ij}^m N_{mk}^l = ∑_m N_{jk}^m N_{im}^l`, commutativity, `b₀` is the unit, every `b_i` is
self-dual (`b_i b_j` contains `b₀` iff `i = j`, once), and Frobenius reciprocity
`N_{ij}^k = N_{ik}^j` (with all duals trivial); multiplicity one means `N_{ij}^k ≤ 1`; simple means
that the only fusion-closed subsets containing `b₀` are `{b₀}` and the whole basis.

Stated here: these properties for the question's matrices, and that the Frobenius–Perron
dimensions are `(1, α, α, α, α+1)` with `α = 1 + √2`, i.e. `d_i d_j = ∑_k N_{ij}^k d_k` for
`d = (1, α, α, α, α+1)` (the type `[[1,1],[α,3],[β,1]]`).

Credit: @yhay81

Not stated: the completeness of the brute-force classification, the two rank-6 extras, and the
question itself (whether these fusion rings are categorifiable by unitary fusion categories).
-/

namespace OMA.S_mo_353368

/-- The fusion coefficients `N i j k` (matrix `i`, row `j`, column `k` in the question). -/
def N : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0], ![1, 1, 1, 0, 0], ![0, 1, 0, 0, 1], ![0, 0, 0, 1, 1], ![0, 0, 1, 1, 1]],
    ![![0, 0, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 1, 1, 0], ![0, 0, 1, 0, 1], ![0, 1, 0, 1, 1]],
    ![![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 1], ![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]],
    ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 1], ![1, 1, 1, 1, 1]]]

theorem main :
    (∀ i j k l : Fin 5, ∑ m, N i j m * N m k l = ∑ m, N j k m * N i m l) ∧
    (∀ i j k : Fin 5, N i j k = N j i k) ∧
    (∀ j k : Fin 5, N 0 j k = if j = k then 1 else 0) ∧
    (∀ i j : Fin 5, N i j 0 = if i = j then 1 else 0) ∧
    (∀ i j k : Fin 5, N i j k = N i k j) ∧
    (∀ i j k : Fin 5, N i j k ≤ 1) ∧
    (∀ S : Finset (Fin 5), 0 ∈ S → (∀ i ∈ S, ∀ j ∈ S, ∀ k, N i j k ≠ 0 → k ∈ S) →
      S = {0} ∨ S = Finset.univ) ∧
    (∀ i j : Fin 5,
      ![1, 1 + √2, 1 + √2, 1 + √2, 2 + √2] i * ![1, 1 + √2, 1 + √2, 1 + √2, 2 + √2] j =
        ∑ k, (N i j k : ℝ) * ![1, 1 + √2, 1 + √2, 1 + √2, 2 + √2] k) := by
  sorry

end OMA.S_mo_353368
