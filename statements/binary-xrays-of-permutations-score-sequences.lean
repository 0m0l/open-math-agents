import Mathlib

/-!
# Binary X-rays of permutations and score sequences of tournaments

Source: https://arxiv.org/abs/math/0506334 (Conjecture 5 of C. Bebeacua, T. Mansour,
A. Postnikov and S. Severini, On the X-rays of permutations, Electron. Notes Discrete Math. 20
(2005) 193-203; arXiv v1, the only version)

Let `S_n` be the set of all permutations of `[n] = {1, 2, …, n}` and let `P_π` be the
permutation matrix of `π ∈ S_n`. For `k = 2, …, 2n` the `(k-1)`-th antidiagonal sum of `P_π` is
`x_{k-1}(π) = ∑_{i+j=k} [P_π]_{i,j}`, and the word `x(π) = x_1(π) x_2(π) … x_{2n-1}(π)` is the
(antidiagonal) X-ray of `π`. The X-ray `x(π)` is binary if `x_i(π) ∈ {0, 1}` for every
`1 ≤ i ≤ 2n-1`.

Conjecture 5. All binary X-rays of permutations in `S_n` are in a bijective correspondence with
the integer lattice points `(x_1, …, x_n)` of the polytope given by the inequalities
`x_1 + ⋯ + x_i ≥ i^2` for `i = 1, …, n`, `x_1 + ⋯ + x_n = n^2`, and `x_{i+1} - x_i ≥ 1` for
`i = 1, …, n-1`. For a permutation `w ∈ S_n`, the corresponding sequence `(x_1, …, x_n)` is
defined as the increasing rearrangement of the sequence `(w_1, w_2 + 1, w_3 + 2, …, w_n + n - 1)`.

The paper shows (Proposition 4 and the remark after the conjecture) that this sequence is a
lattice point of the polytope and that distinct binary X-rays give distinct points, so only
surjectivity is open. By Landau's theorem (the polytope of Proposition 4), the lattice points
are exactly the sequences `x_i = d_i + i` with `d_1 ≤ ⋯ ≤ d_n` the score sequence (nondecreasing
out-degrees) of a tournament on `n` vertices. So the conjecture says, equivalently (this is the
form on the problem page), that for every `n ≥ 1` and every tournament score sequence
`d_1 ≤ ⋯ ≤ d_n` there is a permutation `π` of `[n]` with
`{j + π(j) : j ∈ [n]} = {d_i + i + 1 : i ∈ [n]}`, that is, the number of binary X-rays of
permutations in `S_n` equals the number of score sequences of tournaments on `n` vertices
(OEIS A000571).

Conventions:
- `n ≥ 1`, as in the source (`[n] = {1, …, n}`, X-rays of length `2n - 1`); the case `n = 0`
  would hold trivially anyway.
- A permutation `w ∈ S_n` is `w : Equiv.Perm (Fin n)`. `Fin n = {0, …, n-1}` is `[n]` shifted
  down by one: a row, column, position or value `i` in Lean is `i + 1` in the paper. The
  permutation matrix is Mathlib's `w.permMatrix ℕ`, whose entry `(i, j)` is `1` if `w i = j` and
  `0` otherwise (the transposed convention gives the same X-ray, since `x(π) = x(π⁻¹)`).
- `xray w m` is the paper's `x_m(w)` for `m = 1, …, 2n-1`: the sum of the entries `(i, j)` of
  the permutation matrix with `(i + 1) + (j + 1) = m + 1`. It is `0` for every other `m : ℕ`, so
  an X-ray is stored as a function `ℕ → ℕ` vanishing outside `[1, 2n-1]`, and two permutations
  have the same X-ray word exactly when these functions are equal.
- `binaryXrays n` is the set of binary X-rays of permutations in `S_n`: a set of words, not of
  permutations (different permutations, such as `w` and `w⁻¹`, may have the same X-ray).
- `latticePoints n` is the set of integer points of the polytope, as functions `Fin n → ℤ` with
  `x_i` at index `i - 1`; the three families of inequalities are copied verbatim, the first one
  bounding the sum of the first `k` coordinates for `k = 1, …, n`.
- `shiftedSeq w` is `(w_1, w_2 + 1, …, w_n + n - 1)`: at index `j` (the paper's `j + 1`) it is
  `(w j + 1) + j`, which is also the position of the one of row `j + 1` in the X-ray.
- `x` is the increasing rearrangement of `v` when `x = v ∘ σ` for a permutation `σ` of the
  indices and `x` is monotone (nondecreasing). This determines `x` from `v`; for a binary X-ray
  the entries of `shiftedSeq w` are distinct, so the rearrangement is strictly increasing.
- The bijective correspondence is stated as the existence of an equivalence
  `f : binaryXrays n ≃ latticePoints n` sending the X-ray of every `w` with binary X-ray to the
  increasing rearrangement of `shiftedSeq w`. Every binary X-ray is the X-ray of such a `w` and
  the rearrangement is unique, so such an `f` exists exactly when the paper's map from binary
  X-rays to lattice points is well defined, injective and onto the lattice points.

Credit: @cenyejinxi
-/

namespace OMA.S_binary_xrays_of_permutations_score_sequences

/-- The antidiagonal X-ray of `w ∈ S_n` with the paper's positions: for `1 ≤ m ≤ 2n-1`,
`xray w m = x_m(w)` is the sum of the entries `(i, j)` of the permutation matrix of `w` with
`(i + 1) + (j + 1) = m + 1` (rows and columns of `Fin n` shifted up by one to `[n]`);
it is `0` for every other `m`. -/
def xray {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if ((i : ℕ) + 1) + ((j : ℕ) + 1) = m + 1 then w.permMatrix ℕ i j else 0

/-- The X-ray of `w` is binary: every entry `x_m(w)`, `1 ≤ m ≤ 2n-1`, is `0` or `1`. -/
def IsBinaryXray {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ m ∈ Finset.Icc 1 (2 * n - 1), xray w m = 0 ∨ xray w m = 1

/-- The set of binary X-rays of permutations in `S_n`. -/
def binaryXrays (n : ℕ) : Set (ℕ → ℕ) :=
  {X | ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ xray w = X}

/-- The integer lattice points `(x_1, …, x_n)` of the polytope of Conjecture 5, with `x_i` at
index `i - 1`: `x_1 + ⋯ + x_k ≥ k^2` for `k = 1, …, n`, `x_1 + ⋯ + x_n = n^2`, and
`x_{i+1} - x_i ≥ 1` for `i = 1, …, n-1`. -/
def latticePoints (n : ℕ) : Set (Fin n → ℤ) :=
  {x | (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (k : ℤ) ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), x i) ∧
        ∑ i, x i = (n : ℤ) ^ 2 ∧
        ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → 1 ≤ x j - x i}

/-- The sequence `(w_1, w_2 + 1, …, w_n + n - 1)` of the paper: at index `j` (the paper's
`j + 1`) its entry is `(w j + 1) + j`. -/
def shiftedSeq {n : ℕ} (w : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun j => ((w j : ℕ) : ℤ) + 1 + ((j : ℕ) : ℤ)

/-- `x` is the increasing rearrangement of `v`: a rearrangement `v ∘ σ` that is nondecreasing. -/
def IsIncreasingRearrangement {n : ℕ} (x v : Fin n → ℤ) : Prop :=
  Monotone x ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, x i = v (σ i)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ f : binaryXrays n ≃ latticePoints n,
      ∀ (w : Equiv.Perm (Fin n)) (hw : IsBinaryXray w),
        IsIncreasingRearrangement (f ⟨xray w, w, hw, rfl⟩ : Fin n → ℤ) (shiftedSeq w) := by
  sorry

end OMA.S_binary_xrays_of_permutations_score_sequences
