import Mathlib

namespace OMA.S_mo_288210

/-- Binary digits of `n`, most significant bit first. -/
def bits : ℕ → List Bool
  | 0 => []
  | k + 1 =>
      let m := (k + 1) / 2
      bits m ++ [((k + 1) % 2 == 1)]
termination_by n => n
decreasing_by
  simp_wf
  exact Nat.lt_succ_iff.mp (Nat.div_lt_self (Nat.succ_pos k) (by decide : 1 < 2))

/-- One step of the Calkin–Wilf tree: `false` is the left child, `true` the right child. -/
def step (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if b then (p.1 + p.2, p.2) else (p.1, p.1 + p.2)

/-- Apply a word of left/right moves to a starting lattice point. -/
def applyWord : List Bool → ℤ × ℤ → ℤ × ℤ
  | [], p => p
  | b :: bs, p => applyWord bs (step b p)

/-- Breadth-first Calkin–Wilf enumeration of positive rationals as lattice points. -/
def cw (n : ℕ) : ℤ × ℤ :=
  applyWord ((bits (n + 1)).tail) (1, 1)

/-- Collinearity of three lattice points, expressed by vanishing determinant. -/
def Col (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

theorem main :
    ∀ n : ℕ,
      (∃ i j : ℕ, i < j ∧ j < n ∧ Col (cw i) (cw j) (cw n)) ↔
        n ∉ ({0, 1, 2, 4, 5} : Finset ℕ) := by
  sorry

end OMA.S_mo_288210
