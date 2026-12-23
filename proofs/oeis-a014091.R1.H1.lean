import OMAReductions.R_oeis_a014091_R1

open Nat

theorem P {p} (d : 1 < p) (f : Coprime p (p - 1)!) : p.Prime := by
  rw [coprime_factorial_iff (by omega)] at f
  exact prime_def_minFac.2 ⟨d, by have := minFac_le (by omega : 0 < p); omega⟩

theorem OMA.solution : OMA.R_oeis_a014091_R1.H1 := by
  have : ∀ n < 1003, n % 2 = 1 ∨ n < 4 ∨ ∃ p < 74, 1 < p ∧ p < n - 1 ∧ Coprime p (p - 1)! ∧ Coprime (n - p) (n - p - 1)! := by
    decide +kernel
  intro n a b c
  rcases this n (by omega) with h | h | ⟨p, -, d, e, f, g⟩
  · omega
  · omega
  · exact ⟨p, _, P d f, P (by omega) g, by omega⟩
