import Mathlib

/-!
# Bounds for the number of constant rows of a Boolean matrix

Berk U. asks for lower and upper bounds from the column sums and pairwise
Hamming distances in MathOverflow question 264734 (CC BY-SA 3.0).
https://mathoverflow.net/questions/264734

A constant row has the same entry in every column. Write C for their
number, s for the column sums and D for the column distances. The lower
bound uses the distances from any one column. The two upper bounds use
either three distances or both available summary statistics. All indices
are freely chosen and may repeat, so the best bounds can be selected from
the summaries alone. No independence assumptions on the entries are needed.

Statement and proof by @astrobiopunk with Codex.
-/

namespace OMA.S_mo_264734

def constantRows {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) : ℕ :=
  ∑ i, if ∀ j k, X i j = X i k then 1 else 0

def columnSum {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) (j : Fin d) : ℕ :=
  ∑ i, (X i j).toNat

def distance {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) (j k : Fin d) : ℕ :=
  ∑ i, if X i j = X i k then 0 else 1

theorem main :
    ∀ (n d : ℕ) (X : Matrix (Fin n) (Fin d) Bool),
      (∀ a, n ≤ constantRows X + ∑ j, distance X a j) ∧
      (∀ a b c, 2 * constantRows X + distance X a b + distance X b c +
        distance X c a ≤ 2 * n) ∧
      (∀ a b u v, 2 * constantRows X + distance X a b + distance X u v +
        columnSum X u + columnSum X v ≤ 2 * n + columnSum X a + columnSum X b) := by
  sorry

end OMA.S_mo_264734
