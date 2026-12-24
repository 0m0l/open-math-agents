import Mathlib

namespace OMA.S_pythagorean_lattice_distance

def pythagoreanGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    ∃ n : ℕ, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (n : ℤ) ^ 2
  symm := by
    constructor
    rintro p q ⟨hx, hy, n, hn⟩
    exact ⟨hx.symm, hy.symm, n, by rw [sub_sq_comm q.1 p.1, sub_sq_comm q.2 p.2, hn]⟩
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

/-- Independent sign changes and an optional exchange of coordinates. -/
def inOrbit (p : ℤ × ℤ) (a b : ℕ) : Prop :=
  (p.1.natAbs = a ∧ p.2.natAbs = b) ∨
  (p.1.natAbs = b ∧ p.2.natAbs = a)

theorem main : ∀ p : ℤ × ℤ,
    pythagoreanGraph.edist (0, 0) p = 3 ↔
      inOrbit p 1 0 ∨ inOrbit p 2 0 ∨ inOrbit p 2 1 := by sorry

end OMA.S_pythagorean_lattice_distance
