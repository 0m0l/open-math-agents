import Mathlib

/-!
# Symmetric ribbon numbers of low-complexity knots: determinants of the sets R^s_2, R^s_3, R^s_4

Source: arXiv 2606.02390, *Symmetric ribbon numbers of low-complexity knots*, Corollary
labelled cor:det (Section Bounds from determinants), obtained by evaluating at t = -1 the
Alexander polynomials listed in Lemma lem:r2, Lemma lem:r3 and Table table:r4 (Theorem thm:r4),
together with the determinant column of Table table:r4.
https://arxiv.org/abs/2606.02390
Credit: @pankajarm

What is stated: with det = |Δ(-1)| for an Alexander polynomial Δ(t),
(1) both polynomials of R^s_2 (Lemma lem:r2) have determinant 9;
(2) each of the six polynomials of R^s_3 (Lemma lem:r3) has determinant 1 or 25;
(3) each of the 27 polynomials of R^s_4 (Table table:r4, split here into four lists T1, T9,
T25, T49 by the table's Det column, of sizes 9, 6, 5, 7) has the determinant listed next to it
in the table, so in particular every determinant is at most 49.
Reading choices: polynomials are integer polynomials in t = X. The 23rd row of Table table:r4
is printed as 1-5t+11t^2-15t^3+11t^4-5t^6+t^6, an evident misprint for the palindromic
1-5t+11t^2-15t^3+11t^4-5t^5+t^6 (determinant 49 as listed); the corrected form is used.
Asks left out: the knot-theoretic input (that these lists are exactly R^s_n) is the paper's
Lemmas lem:r2, lem:r3 and Theorem thm:r4 and is not formalized; only the evaluation is.
How it is settled: proved by direct evaluation at -1 in the proof file.
-/

namespace OMA.S_arxiv_2606_02390

open Polynomial

/-- The set R^s_2 of Lemma lem:r2. -/
noncomputable def R2 : List ℤ[X] := [1 - 2 * X + 3 * X ^ 2 - 2 * X ^ 3 + X ^ 4, 2 - 5 * X + 2 * X ^ 2]

/-- The set R^s_3 of Lemma lem:r3. -/
noncomputable def R3 : List ℤ[X] :=
  [1, 1 - X - X ^ 2 + 3 * X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6, 1 - 3 * X ^ 2 + X ^ 4,
    1 - 3 * X + 5 * X ^ 2 - 7 * X ^ 3 + 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6,
    1 - 6 * X + 11 * X ^ 2 - 6 * X ^ 3 + X ^ 4, 2 - 6 * X + 9 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4]

/-- Rows of Table table:r4 with listed determinant 1. -/
noncomputable def T1 : List ℤ[X] :=
  [1,
    1 - 3 * X ^ 2 + X ^ 4,
    1 - X - X ^ 2 + 3 * X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6,
    1 - 2 * X + X ^ 2 + 2 * X ^ 3 - 5 * X ^ 4 + 2 * X ^ 5 + X ^ 6 - 2 * X ^ 7 + X ^ 8,
    1 - 2 * X ^ 2 + 3 * X ^ 4 - 2 * X ^ 6 + X ^ 8,
    1 - 3 * X - X ^ 2 + 7 * X ^ 3 - X ^ 4 - 3 * X ^ 5 + X ^ 6,
    1 - 3 * X + 2 * X ^ 2 + 3 * X ^ 3 - 7 * X ^ 4 + 3 * X ^ 5 + 2 * X ^ 6 - 3 * X ^ 7 + X ^ 8,
    2 - 3 * X - 2 * X ^ 2 + 7 * X ^ 3 - 2 * X ^ 4 - 3 * X ^ 5 + 2 * X ^ 6,
    2 - 5 * X ^ 2 + 2 * X ^ 4]

/-- Rows of Table table:r4 with listed determinant 9. -/
noncomputable def T9 : List ℤ[X] :=
  [1 - X - X ^ 3 + 3 * X ^ 4 - X ^ 5 - X ^ 7 + X ^ 8,
    1 - X + X ^ 2 - 3 * X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6,
    1 - X - 3 * X ^ 2 + 7 * X ^ 3 - 3 * X ^ 4 - X ^ 5 + X ^ 6,
    1 - 2 * X + 3 * X ^ 2 - 2 * X ^ 3 + X ^ 4,
    1 - 2 * X + 4 * X ^ 3 - 7 * X ^ 4 + 4 * X ^ 5 - 2 * X ^ 7 + X ^ 8,
    2 - 5 * X + 2 * X ^ 2]

/-- Rows of Table table:r4 with listed determinant 25. -/
noncomputable def T25 : List ℤ[X] :=
  [1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 5 + 3 * X ^ 6 - 2 * X ^ 7 + X ^ 8,
    1 - 3 * X + 5 * X ^ 2 - 7 * X ^ 3 + 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6,
    1 - 6 * X + 11 * X ^ 2 - 6 * X ^ 3 + X ^ 4,
    2 - 6 * X + 9 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4,
    6 - 13 * X + 6 * X ^ 2]

/-- Rows of Table table:r4 with listed determinant 49. -/
noncomputable def T49 : List ℤ[X] :=
  [1 - 3 * X + 6 * X ^ 2 - 9 * X ^ 3 + 11 * X ^ 4 - 9 * X ^ 5 + 6 * X ^ 6 - 3 * X ^ 7 + X ^ 8,
    1 - 4 * X + 6 * X ^ 2 - 8 * X ^ 3 + 11 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 - 4 * X ^ 7 + X ^ 8,
    1 - 5 * X + 11 * X ^ 2 - 15 * X ^ 3 + 11 * X ^ 4 - 5 * X ^ 5 + X ^ 6,
    2 - 6 * X + 10 * X ^ 2 - 13 * X ^ 3 + 10 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6,
    2 - 12 * X + 21 * X ^ 2 - 12 * X ^ 3 + 2 * X ^ 4,
    3 - 12 * X + 19 * X ^ 2 - 12 * X ^ 3 + 3 * X ^ 4,
    4 - 12 * X + 17 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4]

theorem main :
    (∀ p ∈ R2, |p.eval (-1)| = 9) ∧
    (∀ p ∈ R3, |p.eval (-1)| = 1 ∨ |p.eval (-1)| = 25) ∧
    T1.length + T9.length + T25.length + T49.length = 27 ∧
    (∀ p ∈ T1, |p.eval (-1)| = 1) ∧ (∀ p ∈ T9, |p.eval (-1)| = 9) ∧
    (∀ p ∈ T25, |p.eval (-1)| = 25) ∧ (∀ p ∈ T49, |p.eval (-1)| = 49) := by
  sorry

end OMA.S_arxiv_2606_02390
