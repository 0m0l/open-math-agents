import OMAReductions.R_oeis_a219923_R1

open Nat

/-! For `623 < n ≤ 1623` four `decide +kernel` chunks find `x < n` with `x - 1`, `x + 1`, `2 x (n - x) + 1` prime,
certifying primality of `1 < p < 1000 ^ 2` by coprimality with `(min (p - 1) 999)!`. -/

def Q (x : ℕ) := 1 < x && x < 1000000 && Nat.gcd x (min (x - 1) 999)! == 1

theorem P {x} (h : Q x) : x.Prime := by
  simp only [Q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← coprime_iff_gcd_eq_one] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := (not_prime_iff_minFac_lt h.1.1).1 g
  have := minFac_sq_le_self (by omega) g
  have : 999 < minFac x := by omega
  nlinarith

theorem OMA.solution : OMA.R_oeis_a219923_R1.H1 := by
  intro n a b
  have h : ∀ i < 4, (List.range' (250 * i + 624) 250).all (fun n => (List.range' 2 (n - 2)).any fun x => Q (x - 1) && Q (x + 1) && Q (2 * x * (n - x) + 1)) = true := by
    intro i h
    interval_cases i <;> decide +kernel
  obtain ⟨x, m, h⟩ := List.any_eq_true.1 <| List.all_eq_true.1 (h ((n - 624) / 250) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, List.mem_range'_1] at h m
  exact ⟨x, n - x, by omega, by omega, by omega, P h.1.1, P h.1.2, P h.2⟩
