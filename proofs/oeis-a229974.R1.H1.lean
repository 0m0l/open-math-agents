import OMAReductions.R_oeis_a229974_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 980100 && Coprime p (min (p - 1) 989)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 990 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

theorem OMA.solution : OMA.R_oeis_a229974_R1.H1 := by
  have h : ∀ c < 27, (List.range' (4 + 30 * c) 30).all fun n => (List.range' 1 425).any fun y => [2, 3, 6].any fun x => y + x < n && Q (2 * x - 1) && Q (2 * x + 1) && Q (2 * x * y - 1) && Q (2 * x * y + 1) && Q (2 * x * y * (n - x - y) - 1) && Q (2 * x * y * (n - x - y) + 1) := by
    intro c _; interval_cases c <;> decide +kernel
  intro n a b
  obtain ⟨y, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h ((n - 4) / 30) (by omega)) n (by simp; omega))
  obtain ⟨x, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range'_1] at h c
  obtain ⟨⟨⟨⟨⟨⟨i, d⟩, e⟩, f⟩, g⟩, j⟩, k⟩ := h
  have := (P d).two_le
  exact ⟨x, y, n - x - y, by omega, by omega, by omega, by omega, P d, P e, P f, P g, P j, P k⟩
