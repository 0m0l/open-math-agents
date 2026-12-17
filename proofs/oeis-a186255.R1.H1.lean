import OMAReductions.R_oeis_a186255_R1

open OMA.S_oeis_a186255

namespace OMA.A186255

-- Carry the current value forward so each term of the recurrence is evaluated once.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, i, x =>
    (decide (x ≠ 0) || decide (3 * i + 2).Prime) &&
      scan k (i + 1) (Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * (i + 1) - 1) : ℤ)))

private theorem scan_sound (k i n : ℕ) (hi : 1 ≤ i) (lo : i ≤ n) (up : n < i + k)
    (h : scan k i (u i) = true) (hz : u n = 0) : (3 * n + 2).Prime := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with rfl | hlt
    · simpa [hz] using h.1
    · apply ih (i + 1) (by omega) hlt (by omega)
      cases i with
      | zero => omega
      | succ j =>
        rw [u]
        exact h.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem checked : scan 2998 3 (u 3) = true := by decide +kernel

end OMA.A186255

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := by
  intro n hn hb hz
  exact OMA.A186255.scan_sound 2998 3 n (by decide) hn (by omega) OMA.A186255.checked hz
