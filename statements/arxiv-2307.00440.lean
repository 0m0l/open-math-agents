import Mathlib

/-!
# Tower arcs in a frieze over Z[√2] have weight (1 + √2)^n

Source: https://arxiv.org/abs/2307.00440, Lemma 2, Lemma 3 and Corollary 1 (Esther Banaian,
Libby Farrell, Amy Tao, Kayla Wright and Joy Zhichun Zhang, "Friezes over Z[√2]")

A frieze on a polygon with vertices 0, ..., N - 1 (Definition 1 of the paper) is a symmetric
weight f(i, j) on pairs of vertices which vanishes exactly on the diagonal, equals 1 on the
boundary edges, and satisfies the Ptolemy relation
f(i, j) f(k, l) = f(i, l) f(j, k) + f(i, k) f(j, l) for crossing diagonals (i, j) and (k, l).

An m-tower (Definition 5) is a triangle followed by a straight row (a stack) of m quadrilaterals.
Label the roof point 0, so that the triangle is (0, 1, N - 1) and the arcs of the dissection are
(i, N - i) for 1 ≤ i ≤ m + 1 (this is the labelling of the proof of Theorem 1, where N = 2m + 3;
we allow N ≥ 2m + 3, so the tower may be a piece of a larger dissected polygon). The frieze of
the dissection has weight 1 on the arcs of the dissection and weight √2 on both diagonals of
each quadrilateral, and these are the only properties of it that we assume.

Let s_0 = 0, d_0 = 1, s_n = √2 s_{n-1} + d_{n-1}, d_n = √2 d_{n-1} + s_{n-1}. The theorem says
that for 0 ≤ n ≤ m:
* (Lemma 2 with Definition 6) the arc joining two vertices on the same side of the stack which
  are n steps apart has weight s_n, and the arc from a vertex to the vertex on the opposite
  side n steps along has weight d_n, for the arcs starting at the first arc (1, N - 1) of the
  stack;
* (Lemma 3) s_n + d_n = (1 + √2)^n;
* (Corollary 1) the tower arcs (0, 1 + n) and (0, N - 1 - n) from the roof point, which pass
  through n quadrilaterals, have weight (1 + √2)^n. In particular they are units of Z[√2],
  which is the key step of Theorem 1 of the paper.

Modelling notes. The weight is a function on pairs of natural numbers, and only its values on
vertices smaller than N are constrained. The paper allows any integral domain; its friezes take
values in Z[√2], and we work in the real numbers. The second recurrence of Lemma 2 is printed
in the paper with d_{n-1} on the left hand side; this is a misprint for d_n, as the listed
values 1, √2, 3, 5√2 and the proofs of Lemma 3 and Proposition 2 show. Conjecture 1 of the paper
(the converse of Theorem 1) is open and is not what is stated here.
-/

namespace OMA.S_arxiv_2307_00440

/-- A frieze on the polygon with vertices `0, ..., N - 1` over the reals (Definition 1):
the weight vanishes exactly on the diagonal, is `1` on boundary edges, is symmetric, and
satisfies the Ptolemy relation for crossing diagonals `(i, j)` and `(k, l)`, `i < k < j < l`. -/
def IsFrieze (N : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, i < N → j < N → (f i j = 0 ↔ i = j)) ∧
  (∀ i, i + 1 < N → f i (i + 1) = 1) ∧
  f (N - 1) 0 = 1 ∧
  (∀ i j, i < N → j < N → f i j = f j i) ∧
  (∀ i k j l, i < k → k < j → j < l → l < N →
    f i j * f k l = f i l * f j k + f i k * f j l)

/-- The pair `(s_n, d_n)` of Lemma 2: `(s_0, d_0) = (0, 1)`, `s_n = √2 s_{n-1} + d_{n-1}`,
`d_n = √2 d_{n-1} + s_{n-1}`. -/
noncomputable def sd : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => (Real.sqrt 2 * (sd n).1 + (sd n).2, Real.sqrt 2 * (sd n).2 + (sd n).1)

theorem main : ∀ (N m : ℕ) (f : ℕ → ℕ → ℝ), 2 * m + 3 ≤ N → IsFrieze N f →
    (∀ i, 1 ≤ i → i ≤ m + 1 → f i (N - i) = 1) →
    (∀ i, 1 ≤ i → i ≤ m → f i (N - 1 - i) = Real.sqrt 2 ∧ f (i + 1) (N - i) = Real.sqrt 2) →
    ∀ n, n ≤ m →
      f 1 (1 + n) = (sd n).1 ∧ f 1 (N - 1 - n) = (sd n).2 ∧
      f (N - 1) (N - 1 - n) = (sd n).1 ∧ f (N - 1) (1 + n) = (sd n).2 ∧
      (sd n).1 + (sd n).2 = (1 + Real.sqrt 2) ^ n ∧
      f 0 (1 + n) = (1 + Real.sqrt 2) ^ n ∧ f 0 (N - 1 - n) = (1 + Real.sqrt 2) ^ n := by
  sorry

end OMA.S_arxiv_2307_00440
