import OMAReductions.R_oeis_a220431_R1

open Nat

/-! For `3 < n ≤ 1003` a kernel search finds `x < n` with `3x - 1`, `3x + 1` and `x (n - x) - 1` prime. `Q m x` certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

theorem M : (List.range' 4 1000).all fun n => (List.range 351).any fun x => Q 32 (3 * x - 1) && Q 32 (3 * x + 1) && Q 411 (x * (n - x) - 1) && Nat.blt x n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a220431_R1.H1 := by
  intro n a b
  obtain ⟨x, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 M n (List.mem_range'_1.2 ⟨a, by omega⟩))
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have := (P h.1.1.1).two_le
  exact ⟨x, n - x, by omega, by omega, by omega, P h.1.1.1, P h.1.1.2, P h.1.2⟩
