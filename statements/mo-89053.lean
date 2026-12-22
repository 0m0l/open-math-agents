import Mathlib

/-!
# The nonterminal P-positions of the (1,2)-generalized diagonal Wythoff Nim
Source: https://mathoverflow.net/questions/89053
Credit: @jaredwilder

READING CHOICES:
- The author explicitly asserts that the nonterminal P-positions partition the positive integers. This statement formalizes that assertion, not the separate question about four asymptotic beams.
- A game position is a pair of natural heap sizes. A move strictly reduces one heap, both heaps equally, or both heaps in the ratio one to two, in either order.
- A P-position for normal play is recursively a position with no move to another P-position; every move decreases the sum of heap sizes.
- Upper positions are ordered with strictly smaller first coordinate. Each positive heap count belongs to exactly one such nonterminal P-position, either as its smaller or larger coordinate.
- We use the full domain of nonnegative integer heap sizes, including the terminal zero-zero position, excluded from the uniqueness quantification.
-/

namespace OMA.S_mo_89053


def Move (s t : ℕ × ℕ) : Prop :=
    (t.1 < s.1 ∧ t.2 = s.2) ∨
    (t.1 = s.1 ∧ t.2 < s.2) ∨
    ∃ k : ℕ, 0 < k ∧
       ((s.1 = t.1 + k ∧ s.2 = t.2 + k) ∨
        (s.1 = t.1 + k ∧ s.2 = t.2 + 2 * k) ∨
        (s.1 = t.1 + 2 * k ∧ s.2 = t.2 + k))

noncomputable def IsP (s : ℕ × ℕ) : Prop :=
  (measure (fun s : ℕ × ℕ => s.1 + s.2)).wf.fix
    (fun s rec => ∀ t, ∀ h : t.1 + t.2 < s.1 + s.2, Move s t → ¬ rec t h) s


/-- Every positive integer occurs in exactly one upper nonterminal P-position. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃! t : ℕ × ℕ, t.1 < t.2 ∧ IsP t ∧ (t.1 = n ∨ t.2 = n) := by
  sorry

end OMA.S_mo_89053
