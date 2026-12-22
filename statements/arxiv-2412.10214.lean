import Mathlib

namespace OMA.S_arxiv_2412_10214

/- A permutation can be grown by inserting its letters in increasing order.
Initially one gap contains the entire word. At a letter, fill its gap,
retaining a gap on each side on which larger letters still occur.
Index the letters of a nonempty word by Fin (n+1), starting at zero. -/
abbrev Letter (n : ℕ) := Fin (n + 1)

def bit {n} (i endpoint : Letter n) : ℕ := if i < endpoint then 1 else 0

/- Before filling a gap, 'before' counts the other gaps on the chosen side.
After filling it, 'after' counts the gaps on that side excluding a gap
touching the outer boundary. The endpoint letter closes that boundary. -/
def Side {n} (endpoint i : Letter n) (before after : ℕ) : Prop :=
  if i < endpoint then after ≤ before ∧ before ≤ after + 1
  else if i = endpoint then before = 0 ∧ after = 0
  else before ≤ after ∧ after ≤ before + 1

structure Gaps (n : ℕ) where
  first : Letter n
  last : Letter n
  leftAfter : Letter n → ℕ
  leftBefore : Letter n → ℕ
  rightBefore : Letter n → ℕ
  rightAfter : Letter n → ℕ

def Valid {n} (w : Gaps n) : Prop :=
  (∀ i, Side w.first i (w.leftBefore i) (w.leftAfter i)) ∧
  (∀ i, Side w.last i (w.rightBefore i) (w.rightAfter i)) ∧
  w.leftBefore 0 = 0 ∧ w.rightBefore 0 = 0 ∧
  w.leftAfter (Fin.last n) = 0 ∧ w.rightAfter (Fin.last n) = 0 ∧
  ∀ i j : Letter n, i.val + 1 = j.val →
    w.leftBefore j + w.rightBefore j + 1 =
      w.leftAfter i + w.rightAfter i + bit i w.first + bit i w.last

def Words : ℕ → Type
  | 0 => Unit
  | n + 1 => {w : Gaps n // Valid w}

structure Counts where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

/- At the middle-ranked letter of a length-three pattern, count adjacent
edges crossing its value. On its left take ascents (13-2) or descents
(31-2). On its right take ascents (2-13) or descents (2-31). -/
def counts : (k : ℕ) → Words k → Counts
  | 0, _ => ⟨0, 0, 0, 0⟩
  | _ + 1, w => ⟨∑ i, w.val.leftAfter i, ∑ i, w.val.leftBefore i,
                    ∑ i, w.val.rightBefore i, ∑ i, w.val.rightAfter i⟩

def equidistributed {α : Type} (f g : α → ℕ × ℕ × ℕ) : Prop :=
  ∃ e : α ≃ α, ∀ x, f x = g (e x)

theorem main : ∀ n : ℕ,
    (equidistributed (fun w => ((counts n w).q, (counts n w).r, (counts n w).s))
      (fun w => ((counts n w).q, (counts n w).s, (counts n w).r))) ∧
    (equidistributed (fun w => ((counts n w).p, (counts n w).r, (counts n w).s))
      (fun w => ((counts n w).p, (counts n w).s, (counts n w).r))) ∧
    (equidistributed (fun w => ((counts n w).p, (counts n w).q, (counts n w).s))
      (fun w => ((counts n w).q, (counts n w).p, (counts n w).s))) ∧
    (equidistributed (fun w => ((counts n w).p, (counts n w).q, (counts n w).r))
      (fun w => ((counts n w).q, (counts n w).p, (counts n w).r))) := by sorry

end OMA.S_arxiv_2412_10214
