import Mathlib

/-!
Source: https://mathoverflow.net/questions/83276

When uniformly sampling M distinct rectangle vectors on an n by n grid,
can one express the specified rectangle with small real coefficients with
high probability near the basis scale? The pair of grid coordinates is used
directly to index the standard basis. Each rectangle has increasing endpoints
in each direction, and its vector has the four indicated signed corner entries.
A representation may omit sampled vectors, which assigns them coefficient zero.
The failure probability is the number of failing samples divided by the total
number of M-element subsets. Its upper bound is n squared divided by M+1,
even with coefficients of absolute value at most one. Thus every sample size
growing faster than n squared suffices, in particular the proposed logarithmic
multiple. The lower bound counts samples avoiding the specified first corner.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_83276

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Rect (n : ℕ) := Edge n × Edge n
abbrev Space (n : ℕ) := Fin n × Fin n → ℝ

def side {n : ℕ} (e : Edge n) (i : Fin n) : ℝ :=
  (if i=e.val.1 then 1 else 0) - (if i=e.val.2 then 1 else 0)

def vec {n : ℕ} (r : Rect n) : Space n := fun p => side r.1 p.1 * side r.2 p.2

def Small {n : ℕ} (s : Finset (Rect n)) (r : Rect n) : Prop :=
  ∃ (u : Finset (Rect n)) (c : Rect n → ℝ), u ⊆ s ∧ (∀ q∈u, |c q|≤1) ∧
    (∑ q∈u, c q • vec q) = vec r

noncomputable def fails {n : ℕ} (m : ℕ) (r : Rect n) : Finset (Finset (Rect n)) := by
  classical
  exact (Finset.univ.powersetCard m).filter fun s => ¬Small s r

def avoids {n : ℕ} (r : Rect n) : Finset (Rect n) :=
  Finset.univ.filter fun q => (q.1.val.1≠r.1.val.1 ∧ q.1.val.2≠r.1.val.1) ∨
    (q.2.val.1≠r.2.val.1 ∧ q.2.val.2≠r.2.val.1)

theorem main : ∀ (n m : ℕ) (r : Rect n),
    (avoids r).card.choose m ≤ (fails m r).card ∧
    (m+1)*(fails m r).card ≤ (n^2)*(Fintype.card (Rect n)).choose m := by
  sorry

end OMA.S_mo_83276
