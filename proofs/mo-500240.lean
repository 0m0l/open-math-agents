import OMAStatements.S_mo_500240
import Mathlib

/-!
Disproof. Take the four points `A = (5, 0)`, `B = (-3, 4)`, `C = (-3, -4)` and `D = (-4, 0)`.

* All four lie in the closed disk of radius `5` about the origin, and `A, B, C` lie on its
  boundary. No circle of radius `< 5` encloses `A, B, C`: with the weights `6, 5, 5`,
  `6|A - c|² + 5|B - c|² + 5|C - c|² = 400 + 16|c|² ≥ 400`. So the circle of radius `5` about
  the origin is a smallest enclosing circle.
* The squared distances are `|AB|² = |AC|² = 80`, `|BC|² = 64`, `|AD|² = 81`,
  `|BD|² = |CD|² = 17`. So the only pair at maximal distance is `{A, D}`, but `D` is at
  distance `4` from the center, not on the circle.
-/

open OMA.S_mo_500240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ := h {(5, 0), (-3, 4), (-3, -4), (-4, 0)} ⟨(5, 0), by simp⟩ 0 5
    ⟨by norm_num [Encloses, edist2, Real.sqrt_le_iff], fun c r hc => by
      have := hc (5, 0); have := hc (-3, 4); have := hc (-3, -4)
      simp [edist2, Real.sqrt_le_iff] at *
      nlinarith [sq_nonneg c.1, sq_nonneg c.2]⟩
  have := hmax (5, 0) (by simp) (-4, 0) (by simp)
  simp [edist2] at hp hq hpc hqc this
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> norm_num [Real.le_sqrt] at *
