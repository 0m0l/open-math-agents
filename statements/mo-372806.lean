import Mathlib

/-!
# MathOverflow 372806: a product formula for the amajor distribution?

URL: https://mathoverflow.net/questions/372806

Question (in our words): for a standard Young tableau `T`, call `i` an ascent of `T` when
`i + 1` lies in a strictly higher row than `i`, and let `amaj T` be the sum of the ascents.
Krattenthaler gave a determinant for the distribution of `amaj` over standard Young tableaux
of a skew shape. For a straight shape `λ`, is there a simplification like the `q`-hook length
formula, which gives the distribution of the major index as a product?

Encoding choices.
* A shape is a list `l` of positive row lengths in weakly decreasing order (English notation,
  row `0` on top, so a higher row has a smaller index).
* A standard Young tableau of shape `l` with `n = l.sum` cells is encoded by its row word
  `w : Fin n → Fin l.length`, where `w i` is the row containing the entry `i + 1`. The row
  words of standard Young tableaux are exactly the words in which row `r` occurs `l.get r`
  times and every prefix has weakly decreasing row counts; `sytWords l` is this set.
* The entry `i + 1` is an ascent when the entry `i + 2` sits in a strictly higher row, that is
  `w (i + 1) < w i`; `amaj` adds up these entries and `amajPoly l` is the generating
  polynomial of `amaj` over the tableaux of shape `l`.
* A formula like the `q`-hook length formula means a product
  `K q^c ∏ (1 - q^a) / ∏ (1 - q^b)` with `K ≠ 0` and positive `a`, `b`; the `q`-hook length
  formula for the major index has this form (with `K = 1`). `main` claims such a formula for
  every shape; it is false, since for shape `(3, 1)` the distribution is `1 + q^2 + q^3`,
  which has a real root below `-1`. A computer check (not part of the proof) shows the same
  obstruction for `(4, 1)`, `(2, 1, 1)`, `(4, 2)`, `(3, 2, 1)` and `(5, 2)`, while some shapes
  such as `(3, 2)`, `(3, 3)` and `(4, 3)` do give products of cyclotomic polynomials.
  The second question (a symmetric-function proof of Krattenthaler's determinant) is not
  addressed.

Status on MathOverflow: no posted answer, but a comment by Richard Stanley already gives the
same kind of obstruction: for shape `(3, 1, 1)` the distribution `1 + q^2 + 2q^3 + q^4 + q^6` is
irreducible over the rationals, which, in his words, does not augur well for an analogue of the
`q`-hook formula. The negative answer was thus already indicated at the source; this pair makes
it precise for the product form above and checks it in Lean with the shape `(3, 1)`.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_372806

open Polynomial

/-- Row words of the standard Young tableaux of shape `l`: `w i` is the row of the entry
`i + 1`. Row `r` is used `l.get r` times and every prefix has weakly decreasing row counts. -/
def sytWords (l : List ℕ) : Finset (Fin l.sum → Fin l.length) :=
  Finset.univ.filter (fun w =>
    (∀ r : Fin l.length, (Finset.univ.filter (fun i => w i = r)).card = l.get r) ∧
    ∀ m : Fin (l.sum + 1), ∀ r r' : Fin l.length, r ≤ r' →
      (Finset.univ.filter (fun i : Fin l.sum => (i : ℕ) < m ∧ w i = r')).card ≤
        (Finset.univ.filter (fun i : Fin l.sum => (i : ℕ) < m ∧ w i = r)).card)

/-- The amajor index: the sum of the entries `i + 1` such that `i + 2` is in a strictly
higher row than `i + 1`. -/
def amaj (l : List ℕ) (w : Fin l.sum → Fin l.length) : ℕ :=
  ∑ i : Fin l.sum, ∑ j : Fin l.sum,
    if (j : ℕ) = (i : ℕ) + 1 ∧ w j < w i then (i : ℕ) + 1 else 0

/-- The generating polynomial of `amaj` over the standard Young tableaux of shape `l`. -/
noncomputable def amajPoly (l : List ℕ) : Polynomial ℤ :=
  ∑ w ∈ sytWords l, X ^ amaj l w

/-- Every shape would have a product formula `K q^c ∏ (1 - q^a) / ∏ (1 - q^b)` for its
amajor distribution. -/
theorem main : ∀ l : List ℕ, l.Pairwise (fun a b => b ≤ a) → (∀ x ∈ l, 0 < x) →
    ∃ (K : ℤ) (c : ℕ) (A B : Multiset ℕ), K ≠ 0 ∧ (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧
      amajPoly l * (B.map (fun b => 1 - X ^ b)).prod =
        C K * X ^ c * (A.map (fun a => 1 - X ^ a)).prod := by sorry

end OMA.S_mo_372806
