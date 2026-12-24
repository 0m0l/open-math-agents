import OMAReductions.R_oeis_a061357_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 2025 && Coprime p (min (p - 1) 44)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 45 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

theorem OMA.solution : OMA.R_oeis_a061357_R1.H1 := by
  have h : ∀ c < 8, (List.range' (4 + 125 * c) 125).all fun n => (List.range' 2 72).any fun p => p < n && Q p && Q (2 * n - p) := by
    intro c _; interval_cases c <;> decide +kernel
  intro n a b
  obtain ⟨p, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h ((n - 4) / 125) (by omega)) n (by simp; omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range'_1] at h c
  exact ⟨n - p, by omega, by omega, by convert P h.1.2 using 2; omega, by convert P h.2 using 2; omega⟩
