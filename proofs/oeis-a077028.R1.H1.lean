import OMAReductions.R_oeis_a077028_R1

open Nat

/-! For `n ≤ 999` outside `{0, 1, 6, 30, 54}` a kernel search finds `k ≤ n` with `k (n - k) + 1` prime. `Q m x` certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

theorem M : (List.range' 2 998).all fun n => n % 24 == 6 && n < 55 || (List.range 73).any fun k => Q 500 (k * (n - k) + 1) && Nat.ble k n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a077028_R1.H1 := by
  intro n _ _ _ _ _ a
  have := List.all_eq_true.1 M n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, Nat.ble_eq] at this
  obtain _ | ⟨k, -, h, g⟩ := this
  · omega
  exact ⟨k, g, P h⟩
