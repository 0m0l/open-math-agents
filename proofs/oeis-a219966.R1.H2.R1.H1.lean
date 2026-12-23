import OMAReductions.R_oeis_a219966_R1_H2_R1

open Nat

/-! For `1011 < n ≤ 5000` a kernel search over odd `q` finds `q`, `q + 6` and `p = n - q - (n % 2) q` prime. `Q m x`
certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`. The range is checked in four separate kernel
chunks (`G`) to keep memory low. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

def T (n : ℕ) : Bool := (List.range 140).any fun j => Q 16 (2 * j + 1) && Q 16 (2 * j + 1 + 6) && Q 71 (n - (2 * j + 1) - n % 2 * (2 * j + 1)) && Nat.ble (2 * (2 * j + 1)) n

theorem G {m} (a : ℕ) (h : (List.range' a 998).all T) (g : ∀ k, a + 998 ≤ k → k < m → T k) (k) (b : a ≤ k) (d : k < m) : T k :=
  if e : k < a + 998 then List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨b, e⟩) else g k (by omega) d

theorem OMA.solution : OMA.R_oeis_a219966_R1_H2_R1.H1 := by
  intro n _ a b
  have := (G 1012 ?_ <| G 2010 ?_ <| G 3008 ?_ <| G 4006 ?_ fun _ _ _ => by omega) n a (by omega : n < 5001)
  any_goals decide +kernel
  obtain ⟨j, -, h⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have := (P h.1.2).two_le
  exact ⟨_, _, by omega, h.2, P h.1.2, P h.1.1.1, P h.1.1.2⟩
