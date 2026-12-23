import OMAReductions.R_OeisA233566_conjecture_2_R1

/-! For each `n`, a prime `p < 278` with `p ^ 2 * φ (n - p) - 1` prime is found by `decide +kernel` in 40 chunks.
`Q` is a gcd test against `(2 ^ K)!` (built as a product tree `F`), sound below `(2 ^ K + 1) ^ 2`; `R` computes
`φ` by trial division (with the argument normalised to a literal so values are shared across `n`). -/

open Nat

noncomputable section

def F (k : ℕ) : ℕ → ℕ := k.rec succ fun k r a => Nat.mul (r a) (r (Nat.add a (Nat.pow 2 k)))

def Z K x := Nat.blt x ((2 ^ K + 1) ^ 2) && Nat.beq (x.gcd (F K 0)) 1

def Q x := Nat.blt 1 x && (Z 0 x || Z 2 x || Z 4 x || Z 8 x || Z 15 x)

theorem S {x} (h : Q x) : x.Prime := by
  have e (k a) : a ! * F k a = (a + 2 ^ k)! := by
    induction k generalizing a <;> simp_all [F, factorial_succ, pow_succ, ← mul_assoc, mul_comm, two_mul, add_assoc]
  obtain ⟨d, K, h⟩ : 1 < x ∧ ∃ K, Z K x := by aesop (add norm Q)
  simp [Z, coprime_factorial_iff d.ne', by simpa using e K 0] at h
  by_contra g
  nlinarith [minFac_sq_le_self (by omega) g, Nat.mul_le_mul h.2 h.2]

def R (k : ℕ) : ℕ → ℕ → ℕ := k.rec (fun m _ => φ m) fun _ r m d => m.rec 0 fun m _ => (fun m => if Q m then m - 1 else if d ∣ m ∧ Q d then (if d ∣ m / d then d else d - 1) * r (m / d) d else r m (d + 1)) (m + 1)

theorem E (k) : ∀ m d, R k m d = φ m := by
  induction k <;> intro m d <;> cases m <;> simp [R] at * <;> split_ifs <;> simp [totient_prime, ← totient_mul_of_prime_of_dvd, ← totient_mul_of_prime_of_not_dvd, Nat.mul_div_cancel', S, *]

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA233566_conjecture_2_R1.H1 := by
  intro n a b
  have : ∀ j < 40, (List.range' (250 * j + 3) 250).all fun n => ((List.range 278).filter Q).any fun p => p < n && Q (p ^ 2 * R 99 (n - p) 2 - 1) := by
    intro j h; interval_cases j <;> decide +kernel
  simp [E] at this
  have ⟨p, _, h, c, d⟩ := this ((n - 3) / 250) (by omega) n (by omega) (by omega)
  exact ⟨p, c, S h, S d⟩
