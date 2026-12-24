import OMAReductions.R_mo_446469_R2
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_446469_R2.H1 := by
  intro p m d hp hmod _ hd
  letI : Fact p.Prime := ⟨hp⟩
  have hne : p % 4 ≠ 3 := by rw [hmod]; decide
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq hne
  have hscaled : p * m ^ 2 = (u * m) ^ 2 + (v * m) ^ 2 := by
    rw [← huv]
    ring
  rcases hd with rfl | rfl
  · exact ⟨u * m, v * m, 0, 0, by simpa using hscaled⟩
  · refine ⟨u * m, v * m, 1, 1, ?_⟩
    rw [hscaled]
    ring
