import OMAReductions.R_oeis_a059998_R1_H2_R1

open Nat

/-! Ternary Goldbach for `1005 < n ≤ 6000`: `n = (2 + n % 2) + q + r` with odd `q` found by a kernel search. `Q m x`
certifies that `x < (m + 1) ^ 2` is prime by `Nat.gcd x (min (x - 1) m)! = 1`. The range is checked in five separate kernel
chunks (`G`) to keep memory low. -/

def Q (m x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x ((m + 1) * (m + 1)) && Nat.beq (x.gcd (x - 1 - (x - 1 - m))!) 1

theorem P {m x} (h : Q m x) : x.Prime := by
  simp [Q, ← coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [coprime_factorial_iff (by omega)] at f
  by_contra g
  have := minFac_sq_le_self (by omega) g
  rcases (by omega : m < x.minFac ∨ x ≤ x.minFac) with g | g <;> nlinarith [Nat.mul_le_mul g g]

def T (n : ℕ) : Bool := (List.range' 1 70 2).any fun q => Q 1 (2 + n % 2) && Q 11 q && Q 77 (n - 2 - n % 2 - q)

theorem G {m} (a : ℕ) (h : (List.range' a 999).all T) (g : ∀ k, a + 999 ≤ k → k < m → T k) (k) (b : a ≤ k) (d : k < m) : T k :=
  if e : k < a + 999 then List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨b, e⟩) else g k (by omega) d

theorem OMA.solution : OMA.R_oeis_a059998_R1_H2_R1.H1 := by
  intro n _ a b
  have := (G 1006 ?_ <| G 2005 ?_ <| G 3004 ?_ <| G 4003 ?_ <| G 5002 ?_ fun _ _ _ => by omega) n a (by omega : n < 6001)
  any_goals decide +kernel
  obtain ⟨q, -, h⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true] at h
  have := (P h.2).two_le
  exact ⟨_, _, _, P h.1.1, P h.1.2, P h.2, by omega⟩
