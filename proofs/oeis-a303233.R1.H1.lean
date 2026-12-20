import OMAReductions.R_oeis_a303233_R1
import Mathlib.NumberTheory.SumTwoSquares
-- Credit: @LordMike

theorem OMA.solution : OMA.R_oeis_a303233_R1.H1 := by
  unfold OMA.R_oeis_a303233_R1.H1
  intro n c d hle
  dsimp only
  rw [← Nat.eq_sq_add_sq_iff]
  generalize hm : n - (2 ^ c + 2 ^ d) = m
  have tri : ∀ a b : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c + 2 ^ d = n ↔
      2 * m = a * (a + 1) + b * (b + 1) := fun a b => by
    have := (Nat.even_mul_succ_self a).two_dvd
    have := (Nat.even_mul_succ_self b).two_dvd
    omega
  simp only [tri]
  constructor
  · rintro ⟨a, b, h⟩
    rcases le_total a b with hab | hab <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    · exact ⟨a + (a + k) + 1, k, by nlinarith⟩
    · exact ⟨b + k + b + 1, k, by nlinarith⟩
  · rintro ⟨x, y, h⟩
    wlog hyx : y ≤ x generalizing x y
    · exact this y x (by linarith) (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyx
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · ring_nf at h; omega
    · exact ⟨y + j, j, by linarith⟩
