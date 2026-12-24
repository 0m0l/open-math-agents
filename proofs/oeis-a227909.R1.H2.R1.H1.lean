import OMAReductions.R_oeis_a227909_R1_H2_R1

open Nat

/-! For `1001 < n ≤ 2500` a kernel search over odd `p` finds `p`, `q = 2n - p` and `(p - 1)(q + 1) - 1` prime.
`Q m x` certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`; `R` does the same with `4096 !`,
computed as the product tree `F 12 0`. The range is checked in 60 separate kernel chunks to keep memory low. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

def F (k : ℕ) : ℕ → ℕ :=
  Nat.rec Nat.succ (fun k r a => Nat.mul (r a) (r (Nat.add a (Nat.pow 2 k)))) k

theorem E (k a) : F k a * a ! = (a + 2 ^ k)! := by
  induction k generalizing a with
  | zero => simp [F, factorial_succ]
  | succ k ih => show F k a * F k (a + 2 ^ k) * _ = _; rw [mul_comm (F k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]

def R (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 16785409 && Nat.beq (x.gcd (F 12 0)) 1

theorem H {x} (h : R x) : x.Prime := by
  simp [R, ← coprime_iff_gcd_eq_one, show F 12 0 = 4096! by simpa using E 12 0] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  nlinarith [minFac_sq_le_self (by omega) g, Nat.mul_le_mul f f]

def T (n : ℕ) : Bool := (List.range 700).any fun i => Q 37 (2 * i + 1) && Q 70 (2 * n - (2 * i + 1)) && R ((2 * i + 1 - 1) * (2 * n - (2 * i + 1) + 1) - 1)

theorem OMA.solution : OMA.R_oeis_a227909_R1_H2_R1.H1 := by
  intro n _ a b
  have : ∀ k < 60, (List.range' (1002 + 25 * k) 25).all T := by
    intro k _; interval_cases k <;> decide +kernel
  obtain ⟨i, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (this ((n - 1002) / 25) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  simp only [Bool.and_eq_true] at h
  have := (P h.1.2).two_le
  exact ⟨_, _, by omega, P h.1.1, P h.1.2, H h.2⟩
