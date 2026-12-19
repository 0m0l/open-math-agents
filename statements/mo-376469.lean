import Mathlib

/-! Prehomogeneous varieties — https://mathoverflow.net/questions/376469 -/

namespace OMA.S_mo_376469

/-- In homogeneous coordinates on projective three-space, the connected reductive
three-dimensional group SL₂ acts by the standard representation on the first two
coordinates and trivially on the last two. A projective orbit is represented by
its saturated set of nonzero homogeneous vectors. -/
def act (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : ℂ × ℂ × ℂ × ℂ) :
    ℂ × ℂ × ℂ × ℂ :=
  (g.1 0 0 * v.1 + g.1 0 1 * v.2.1,
   g.1 1 0 * v.1 + g.1 1 1 * v.2.1, v.2.2.1, v.2.2.2)

def orbit (v : ℂ × ℂ × ℂ × ℂ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {w | ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∃ c : ℂ, c ≠ 0 ∧ w = c • act g v}

/-- The equal-dimension hypothesis does not even force existence of an open
orbit on a geometrically irreducible projective variety. For the action on ℙ³
above every projective orbit is contained in a proper projective hyperplane, and
its lift is not Euclidean open (hence the orbit is not Zariski open either). -/
theorem main : ∀ v : ℂ × ℂ × ℂ × ℂ, v ≠ 0 →
    (∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0}) ∧
    ¬ IsOpen (orbit v) := by sorry

end OMA.S_mo_376469
