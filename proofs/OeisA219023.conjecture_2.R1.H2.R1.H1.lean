import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1

open Nat

/-! For `3568 < n ≤ 4500` a kernel search over `p ≡ ±1 (mod 6)` (`p ≡ n (mod 3)` when `3 ∤ n`) finds `p` with `p`,
`n ^ 2 - n + p` and `n ^ 2 + n - p` prime. A number `x < (m + 1) ^ 2` coprime to `m !` is prime (`H`); `8192 !` is
computed as the product tree `F 13 0`, and the range is checked in 16 separate kernel chunks (`G`) to keep memory low. -/

def F (k : ℕ) : ℕ → ℕ :=
  Nat.rec Nat.succ (fun k r a => Nat.mul (r a) (r (Nat.add a (Nat.pow 2 k)))) k

theorem E (k a) : F k a * a ! = (a + 2 ^ k)! := by
  induction k generalizing a with
  | zero => simp [F, factorial_succ]
  | succ k ih => show F k a * F k (a + 2 ^ k) * _ = _; rw [mul_comm (F k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]

theorem H {m x} (h : Coprime x m !) (_ : 1 < x := by omega) (_ : x < (m + 1) * (m + 1) := by omega) : x.Prime := by
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  nlinarith [minFac_sq_le_self (by omega) g, Nat.mul_le_mul h h]

def U (n p : ℕ) : Bool := Nat.beq (Nat.gcd p 95!) 1 && Nat.blt n p && Nat.blt p (2 * n) && Nat.beq (Nat.gcd ((n ^ 2 - n + p) * (n ^ 2 + n - p)) (F 13 0)) 1

def T (n : ℕ) : Bool := (List.range 600).any fun i => U n (if n % 3 = 0 then 6 * (n / 6) + 6 * (i / 2) + 1 + 4 * (i % 2) else n + 3 + 3 * (n % 2) + 6 * i)

theorem G {m} (a : ℕ) (h : (List.range' a 59).all T) (g : ∀ k, a + 59 ≤ k → k < m → T k) (k) (b : a ≤ k) (d : k < m) : T k :=
  if e : k < a + 59 then List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨b, e⟩) else g k (by omega) d

theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R1_H2_R1.H1 := by
  intro n _ a b
  have : 12737761 ≤ n ^ 2 ∧ n ^ 2 ≤ 20250000 := by constructor <;> nlinarith
  have := (G 3569 ?_ <| G 3628 ?_ <| G 3687 ?_ <| G 3746 ?_ <| G 3805 ?_ <| G 3864 ?_ <| G 3923 ?_ <| G 3982 ?_ <| G 4041 ?_ <| G 4100 ?_ <| G 4159 ?_ <| G 4218 ?_ <| G 4277 ?_ <| G 4336 ?_ <| G 4395 ?_ <| G 4454 ?_ fun _ _ _ => by omega) n a (by omega : n < 4501)
  any_goals decide +kernel
  obtain ⟨i, -, h⟩ := List.any_eq_true.1 this
  simp only [U, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, ← coprime_iff_gcd_eq_one, coprime_mul_iff_left, show F 13 0 = 8192! by simpa using E 13 0] at h
  obtain ⟨⟨⟨e, c⟩, d⟩, f, g⟩ := h
  exact ⟨_, H e, c, d, H f, H g⟩
