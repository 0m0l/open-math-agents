import OMAReductions.R_oeis_a059998_R1

open Nat

/-! Ternary Goldbach for `5 < n ≤ 1005`: `n = (2 + n % 2) + q + r` with `q` found by a kernel search. `Q m x` certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

theorem M : (List.range' 6 1000).all fun n => (List.range 80).any fun q => Q 1 (2 + n % 2) && Q 8 q && Q 31 (n - 2 - n % 2 - q) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a059998_R1.H1 := by
  intro n a b
  obtain ⟨q, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 M n (List.mem_range'_1.2 ⟨a, by omega⟩))
  simp only [Bool.and_eq_true] at h
  have := (P h.2).two_le
  exact ⟨_, _, _, P h.1.1, P h.1.2, P h.2, by omega⟩
