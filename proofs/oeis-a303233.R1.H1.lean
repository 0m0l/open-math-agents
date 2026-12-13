import OMAReductions.R_oeis_a303233_R1
import Mathlib.NumberTheory.SumTwoSquares

theorem OMA.solution : OMA.R_oeis_a303233_R1.H1 := by
  intro n c d hle
  have T (a b m : ℕ) : a*(a+1)/2 + b*(b+1)/2 = m ↔ 2*m = a*(a+1) + b*(b+1) := by
    obtain ⟨x, hx⟩ := Nat.even_mul_succ_self a; obtain ⟨y, hy⟩ := Nat.even_mul_succ_self b; omega
  have A (k l m : ℕ) (h : 4*m+1 = (2*k+1)^2 + (2*l)^2) : ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = m := by
    rcases le_or_gt l k with h' | h'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
      exact ⟨2*l+j, j, (T ..).2 (by nlinarith)⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h'
      exact ⟨2*k+j+1, j, (T ..).2 (by nlinarith)⟩
  dsimp only
  rw [show (∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 + 2^c + 2^d = n) ↔ ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = n - (2^c+2^d) from exists₂_congr fun a b => by omega, ← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨a, b, h⟩
    rw [T] at h
    rcases le_total a b with hab | hab <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    exacts [⟨2*a+k+1, k, by nlinarith⟩, ⟨2*b+k+1, k, by nlinarith⟩]
  · rintro ⟨x, y, hxy⟩
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨l, rfl | rfl⟩
    · ring_nf at hxy; omega
    · exact A l k _ (by linarith)
    · exact A k l _ (by linarith)
    · ring_nf at hxy; omega
