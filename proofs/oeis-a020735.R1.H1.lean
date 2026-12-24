import OMAReductions.R_oeis_a020735_R1

open Nat

theorem P {p} (d : 1 < p) (f : Coprime p (p - 1)!) : p.Prime := by
  rw [coprime_factorial_iff (by omega)] at f
  exact prime_def_minFac.2 ⟨d, by have := minFac_le (by omega : 0 < p); omega⟩

theorem OMA.solution : OMA.R_oeis_a020735_R1.H1 := by
  have : ∀ n < 1005, n % 2 = 0 ∨ n < 5 ∨ ∃ m < 20, m ^ 2 + m + 1 < n ∧ Coprime (n - (m ^ 2 + m)) (n - (m ^ 2 + m) - 1)! := by
    decide +kernel
  intro n a b c
  rcases this n (by omega) with h | h | ⟨m, -, d, f⟩
  · omega
  · omega
  · exact ⟨m, _, P (by omega) f, by omega⟩
