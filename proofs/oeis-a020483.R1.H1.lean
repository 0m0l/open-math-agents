import OMAReductions.R_oeis_a020483_R1

open Nat

/-! Each `n ≤ 999` has a prime `p < 80` with `p + 2 * n` prime; both are certified by one `decide +kernel`,
using that `1 < x < 46 ^ 2` coprime to `(min (x - 1) 45)!` is prime. -/

def Q (x : ℕ) := 1 < x && x < 2116 && Nat.gcd x (min (x - 1) 45)! == 1

theorem P {x} (h : Q x) : x.Prime := by
  simp only [Q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← coprime_iff_gcd_eq_one] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := (not_prime_iff_minFac_lt h.1.1).1 g
  have := minFac_sq_le_self (by omega) g
  have : 45 < minFac x := by omega
  nlinarith

theorem OMA.solution : OMA.R_oeis_a020483_R1.H1 := by
  intro n h
  obtain ⟨p, -, h⟩ := List.any_eq_true.1 <| List.all_eq_true.1 (by decide +kernel : (List.range 1000).all fun n => (List.range 80).any fun p => Q p && Q (p + 2 * n)) n (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at h
  exact ⟨p, P h.1, P h.2⟩
