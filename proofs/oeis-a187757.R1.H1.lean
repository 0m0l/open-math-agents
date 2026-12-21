import OMAReductions.R_oeis_a187757_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 6084 && Coprime p (min (p - 1) 77)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 78 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

theorem OMA.solution : OMA.R_oeis_a187757_R1.H1 := by
  have h : ∀ c < 8, (List.range' (2 + 125 * c) 125).all fun n => (List.range' 1 277).any fun y => Q (6 * y + 1) && Q (6 * y + 5) && Q (6 * (n - y) - 1) && Q (6 * (n - y) + 1) := by
    intro c _; interval_cases c <;> decide +kernel
  intro n a b
  obtain ⟨y, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h ((n - 2) / 125) (by omega)) n (by simp; omega))
  simp only [Bool.and_eq_true, List.mem_range'_1] at h c
  have := (P h.1.2).two_le
  exact ⟨n - y, y, by omega, by omega, by omega, P h.1.2, P h.2, P h.1.1.1, P h.1.1.2⟩
