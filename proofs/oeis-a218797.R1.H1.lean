import OMAReductions.R_oeis_a218797_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 13278736 && Coprime p (min (p - 1) 3643)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 3644 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

theorem OMA.solution : OMA.R_oeis_a218797_R1.H1 := by
  have h : (List.range' 1715 114).all fun n => (List.range' 3 917).any fun q => Q q && Q (2 * n - 4 - q) && Q (3 ^ 2 + q ^ 2 + (2 * n - 4 - q) ^ 2) := by decide +kernel
  intro n a b
  obtain ⟨q, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h) n (by simp; omega))
  simp only [Bool.and_eq_true, List.mem_range'_1] at h c
  exact ⟨3, q, 2 * n - 4 - q, by omega, by omega, by omega, prime_three, P h.1.1, P h.1.2, P h.2⟩
