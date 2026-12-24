import OMAReductions.R_OeisA218585_conjecture_2_R1

def F (k : ℕ) : ℕ → ℕ :=
  Nat.rec Nat.succ (fun k r a => Nat.mul (r a) (r (Nat.add a (Nat.pow 2 k)))) k

def q K v := Nat.blt v ((2 ^ K + 1) ^ 2) && Nat.blt 1 v && Nat.gcd v (F K 0) == 1

def Q v := q 15 v || q 8 v || q 4 v

open Nat in
theorem H {v : ℕ} (h : Q v) : v.Prime := by
  have e (k a) : F k a * a ! = (a + 2 ^ k)! := by
    induction k generalizing a with
    | zero => simp [F, factorial_succ]
    | succ k ih => show F k a * F k (a + 2 ^ k) * _ = _; rw [mul_comm (F k a), mul_assoc, ih, ih, pow_succ, mul_two, add_assoc]
  have P K (h : q K v) : v.Prime := by
    simp only [q, Bool.and_eq_true, blt_eq, beq_iff_eq, ← coprime_iff_gcd_eq_one] at h
    obtain ⟨⟨b, d⟩, h⟩ := h
    rw [show F K 0 = (2 ^ K)! by simpa using e K 0, coprime_factorial_iff (by omega)] at h
    by_contra p
    nlinarith [minFac_sq_le_self (by omega) p, Nat.mul_le_mul h h]
  simp only [Q, Bool.or_eq_true] at h
  obtain (h | h) | h := h <;> exact P _ h

def W (t : ℕ → Bool) (f : ℕ) : ℕ → ℕ := Nat.rec id (fun _ r p => bif t p then p else r (p + 1)) f

def V n x := Nat.add (Nat.mul n x) (Nat.pow (Nat.sub n x) 2)

def T n x := Nat.blt 0 x && Nat.blt (3 * x) n && Q (V n x)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_2_R1.H1 := by
  intro n a b
  have h : ∀ i < 50, (List.range' (13 + 400 * i) 400).all (fun n => T n (W (fun x => bif Nat.blt (V n x) 32769 then T n x else Nat.beq (Nat.gcd (V n x) (F 15 0)) 1) 130 1)) = true := by
    intro i h; interval_cases i <;> decide +kernel
  have := List.all_eq_true.1 (h ((n - 13) / 400) (by omega)) n (List.mem_range'_1.2 (by omega))
  simp only [T, Bool.and_eq_true, Nat.blt_eq] at this
  exact ⟨_, this.1.1, this.1.2, H this.2⟩
