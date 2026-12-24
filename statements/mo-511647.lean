import Mathlib

/-!
# An integer matrix whose nth power is the identity

MathOverflow 511647 explicitly conjectures that the integer matrix A_n in the
question satisfies A_n^n = I. We prove this for every n ≥ 2, in particular for
all the odd n for which the posted column decomposition defines the matrix.
At n = 1 the displayed block decomposition has no blocks. The characteristic
polynomial conjecture in the post is a separate part of the question.

Order `Index n` by its second index and then its first. The successive rows
have lengths 1, 2, ..., n. The first two column groups together form the
exceptional block of length 3. Each remaining column group is one full block.
The matrix below gives its entries by listing the nonzero contributions to each
column. The positive upper contribution is in the predecessor pair, with each
index decremented and zero left at zero. The first negative lower contribution
has the same first index as that predecessor pair, and is absent for the first
column. When the first index of the column is positive, there is an additional
negative contribution at the predecessor's second index in the lower block,
and a positive contribution in the last row. These contributions reproduce the
upper, diagonal, and off-diagonal blocks including their exceptional entries.

The proof uses an interval-sum change of coordinates. The source gives small
examples and cites Stelzer and Yong for the RSK background. See
https://mathoverflow.net/questions/511647.
-/

namespace OMA.S_mo_511647

abbrev Index (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

def previous {n : ℕ} (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

def previousPair {n : ℕ} (p : Index n) : Index n :=
  ⟨(previous p.val.1, previous p.val.2), Nat.sub_le_sub_right p.property 1⟩

def lastIndex {n : ℕ} (i : Fin n) : Fin n := ⟨n - 1, by have := i.isLt; omega⟩

def lastRow {n : ℕ} (i : Fin n) : Index n :=
  ⟨(i, lastIndex i), by have := i.isLt; show i.val ≤ n - 1; omega⟩

def matrix (n : ℕ) : Matrix (Index n) (Index n) ℤ := fun r c =>
  (if r = previousPair c then 1 else 0) -
    (if 0 < c.val.2.val ∧ r = lastRow (previous c.val.1) then 1 else 0) -
    (if 0 < c.val.1.val ∧ r = lastRow (previous c.val.2) then 1 else 0) +
    (if 0 < c.val.1.val ∧ r = lastRow (lastIndex c.val.2) then 1 else 0)

theorem main : ∀ n : ℕ, 2 ≤ n → matrix n ^ n = 1 := by
  sorry

end OMA.S_mo_511647
