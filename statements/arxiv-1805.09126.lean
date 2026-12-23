import Mathlib

/-!
# Discrete product rule for the central difference, and negative stencil coefficients

Source: https://arxiv.org/abs/1805.09126, Lemma 3.1 and Lemma 4.3 (Hendrik Ranocha, "Mimetic
Properties of Difference Operators: Product and Chain Rules as for Functions of Bounded Variation
and Entropy Stability of Second Derivatives")

Lemma 3.1. For the classical second order central difference operator D with grid spacing h,
(D u)_i = (u_{i+1} - u_{i-1}) / (2h), and the averaging operator A, (A u)_i = (u_{i+1} + u_{i-1}) / 2,
the product rule D(uv) = (A u)(D v) + (D u)(A v) holds for pointwise products, both on a periodic
grid and on a grid with nodes 0, ..., N and the one-sided boundary closures
(D u)_0 = (u_1 - u_0) / h, (D u)_N = (u_N - u_{N-1}) / h,
(A u)_0 = (u_1 + u_0) / 2, (A u)_N = (u_N + u_{N-1}) / 2.

Lemma 4.3. If a linear approximation (D2 u)_j = sum_k c_k u_{j+k} of the second derivative has
order of accuracy p > 2, then c_k < 0 for some k ≠ 0.

Modelling notes. A periodic grid with n nodes is indexed by `ZMod n`. The bounded grid is indexed
by `ℕ`, with only the nodes 0, ..., N relevant. For Lemma 4.3 the grid `x : ℤ → ℝ` is arbitrary
(not necessarily uniform), the stencil is a finite set `s` of integer offsets, and, as in the
proof in the paper, order of accuracy p > 2 is expressed by the order conditions (47): with
d_k = x_{j+k} - x_j, the sums of c_k d_k^m over the stencil are 0, 0, 2, 0, 0 for m = 0, ..., 4.
Both lemmas are results proved in the paper; no open question of the paper is stated here.
-/

namespace OMA.S_arxiv_1805_09126

/-- Central difference operator on a periodic grid with `n` nodes and spacing `h`. -/
noncomputable def perD (n : ℕ) (h : ℝ) (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  (u (i + 1) - u (i - 1)) / (2 * h)

/-- Averaging operator on a periodic grid with `n` nodes. -/
noncomputable def perA (n : ℕ) (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  (u (i + 1) + u (i - 1)) / 2

/-- Central difference operator on the nodes `0, ..., N` with spacing `h` and one-sided boundary
closures at the nodes `0` and `N`. -/
noncomputable def bdD (N : ℕ) (h : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (u 1 - u 0) / h
  else if i = N then (u N - u (N - 1)) / h
  else (u (i + 1) - u (i - 1)) / (2 * h)

/-- Averaging operator on the nodes `0, ..., N` with boundary closures at the nodes `0` and `N`. -/
noncomputable def bdA (N : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (u 1 + u 0) / 2
  else if i = N then (u N + u (N - 1)) / 2
  else (u (i + 1) + u (i - 1)) / 2

theorem main :
    (∀ (n : ℕ) (h : ℝ) (u v : ZMod n → ℝ) (i : ZMod n), 0 < h →
      perD n h (fun l => u l * v l) i = perA n u i * perD n h v i + perD n h u i * perA n v i) ∧
    (∀ (N : ℕ) (h : ℝ) (u v : ℕ → ℝ) (i : ℕ), 0 < h → 1 ≤ N → i ≤ N →
      bdD N h (fun l => u l * v l) i = bdA N u i * bdD N h v i + bdD N h u i * bdA N v i) ∧
    (∀ (x : ℤ → ℝ) (j : ℤ) (s : Finset ℤ) (c : ℤ → ℝ),
      (∀ m : ℕ, m ≤ 4 →
        ∑ k ∈ s, c k * (x (j + k) - x j) ^ m = if m = 2 then 2 else 0) →
      ∃ k ∈ s, k ≠ 0 ∧ c k < 0) := by
  sorry

end OMA.S_arxiv_1805_09126
