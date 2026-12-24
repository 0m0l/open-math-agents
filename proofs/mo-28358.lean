import OMAStatements.S_mo_28358
import Mathlib
-- Credit: @pankajarm

open Matrix in
theorem OMA.S_mo_28358.aux (n : ℕ) (hn : Even n) (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : OMA.S_mo_28358.IsSignedTournament V) : Odd V.det := by
  obtain ⟨hd, hpm, -⟩ := hV
  have hmap : V.map (Int.castRingHom (ZMod 2)) =
      -(1 + replicateCol Unit (fun _ : Fin n => (-1 : ZMod 2)) *
        replicateRow Unit (fun _ : Fin n => (1 : ZMod 2))) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hd, Matrix.mul_apply]; decide
    · rcases hpm i j h with h' | h' <;> simp [h, h', Matrix.mul_apply]
  have hdet : ((V.det : ℤ) : ZMod 2) = 1 := by
    have := (RingHom.map_det (Int.castRingHom (ZMod 2)) V)
    simp only [eq_intCast] at this
    rw [this, RingHom.mapMatrix_apply, hmap, det_neg, det_one_add_replicateCol_mul_replicateRow]
    obtain ⟨k, rfl⟩ := hn
    simp [dotProduct, ← two_mul]; left; decide
  rcases Int.even_or_odd V.det with h | h
  · rw [← ZMod.intCast_eq_zero_iff_even] at h
    rw [h] at hdet; exact absurd hdet (by decide)
  · exact h

theorem OMA.solution : type_of% @OMA.S_mo_28358.main := fun n hn V hV => OMA.S_mo_28358.aux n hn V hV
