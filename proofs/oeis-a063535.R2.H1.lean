import OMAReductions.R_oeis_a063535_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a063535_R2.H1 := by
  rintro q ⟨k, hq, h⟩
  refine ⟨k, hq, ?_⟩
  have h' : ((Nat.nth Nat.Prime (k + 1) : ℕ) : ℤ) ^ 2 <
      ((Nat.nth Nat.Prime k : ℕ) : ℤ) * ((Nat.nth Nat.Prime (k + 2) : ℕ) : ℤ) := by
    exact_mod_cast h
  nlinarith [sq_nonneg (((Nat.nth Nat.Prime k : ℕ) : ℤ) - ((Nat.nth Nat.Prime (k + 2) : ℕ) : ℤ))]
