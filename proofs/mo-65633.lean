import OMAStatements.S_mo_65633
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E h1 hpos
  have expand (X Y : A) (t : ℝ) :
      E ((t • X + Y) * (t • X + Y)) =
        E (X * X) * (t * t) + 2 * E (X * Y) * t + E (Y * Y) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm Y X,
      map_add, map_smul, smul_eq_mul]
    ring
  constructor
  · intro X Y
    have hd : discrim (E (X * X)) (2 * E (X * Y)) (E (Y * Y)) ≤ 0 := by
      apply discrim_le_zero
      intro t
      rw [← expand]
      exact hpos _
    unfold discrim at hd
    linarith
  · intro X
    have hv : E ((X - E X • (1 : A)) * (X - E X • (1 : A))) =
        E (X * X) - (E X) ^ 2 := by
      rw [sub_eq_add_neg, add_comm X, ← neg_smul, expand, one_mul, one_mul, h1]
      ring
    exact ⟨hv, hv ▸ hpos (X - E X • (1 : A))⟩
