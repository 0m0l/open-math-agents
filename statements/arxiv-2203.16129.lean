import Mathlib

/-!
# The Hamada–Sachar lower bound for projective plane incidence codes

Source: https://arxiv.org/abs/2203.16129 (Introduction)

For a finite projective plane of order p^h, the row space over the field
with p elements of its point-line incidence matrix is conjectured to have
dimension at least ((p+1) choose 2)^h + 1.
-/

namespace OMA.S_arxiv_2203_16129

abbrev PlaneIndex (q : ℕ) := Fin (q ^ 2 + q + 1)

/-- Incidence axioms for a projective plane of the indicated order.
The row index denotes a line and the column index denotes a point. -/
def IsProjectivePlane (q : ℕ) (incident : PlaneIndex q → PlaneIndex q → Prop) : Prop :=
  (∀ l, Set.ncard {x | incident l x} = q + 1) ∧
  (∀ x, Set.ncard {l | incident l x} = q + 1) ∧
  (∀ x y, x ≠ y → ∃! l, incident l x ∧ incident l y) ∧
  (∀ l m, l ≠ m → ∃! x, incident l x ∧ incident m x)

/-- Rank over the prime field of the incidence matrix. -/
noncomputable def incidenceRank (p q : ℕ)
    (incident : PlaneIndex q → PlaneIndex q → Prop) : ℕ := by
  classical
  exact Matrix.rank (fun l x => if incident l x then (1 : ZMod p) else 0 :
    Matrix (PlaneIndex q) (PlaneIndex q) (ZMod p))

theorem main : ∀ p h : ℕ, p.Prime → 0 < h →
    ∀ incident : PlaneIndex (p ^ h) → PlaneIndex (p ^ h) → Prop,
      IsProjectivePlane (p ^ h) incident →
      (Nat.choose (p + 1) 2) ^ h + 1 ≤ incidenceRank p (p ^ h) incident := by
  sorry

end OMA.S_arxiv_2203_16129
