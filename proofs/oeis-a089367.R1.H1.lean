import OMAReductions.R_oeis_a089367_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 67600 && Coprime p (min (p - 1) 259)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 260 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

theorem OMA.solution : OMA.R_oeis_a089367_R1.H1 := by
  have h : (List.range' 1 500).all fun n => (List.range' 2 102).any fun p => Q p && Q ((n + n) * p + 1) := by decide +kernel
  intro n a ⟨m, b⟩ c
  obtain ⟨p, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h) m (by simp; omega))
  simp at h
  exact ⟨p, P h.1, b ▸ P h.2⟩
