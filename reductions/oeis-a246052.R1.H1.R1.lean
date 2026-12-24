import OMAReductions.R_oeis_a246052_R1

-- Problem: oeis-a246052.R1.H1 (Reduction R1)
-- Eliminates `n = 2` unconditionally from `5 ≤ A240978 2` and reduces the remaining
-- divisibility step `A240978 n ≤ 2 * n → A240978 n ∣ T n k` to proving the non-smoothness
-- bound `2 * n < A240978 n` (vacuity), split 50/50 by parity of `n`.

namespace OMA.R_oeis_a246052_R1_H1_R1

open OMA.S_oeis_a246052

/-- Non-smoothness of `A246053 n` for even `n ≥ 4`: its largest prime factor exceeds `2 * n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → 2 * n < A240978 n

/-- Non-smoothness of `A246053 n` for odd `n ≥ 3`: its largest prime factor exceeds `2 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → 2 * n < A240978 n

theorem main : H1 → H2 → OMA.R_oeis_a246052_R1.H1 := by
  intro h1 h2 n k hn _ _ h5 hle
  exfalso
  by_cases hn2 : n = 2
  · omega
  · rcases Nat.even_or_odd n with hev | hod
    · have hn4 : 4 ≤ n := by
        rcases hev with ⟨m, hm⟩
        omega
      have hgt := h1 n hn4 hev
      omega
    · have hn3 : 3 ≤ n := by omega
      have hgt := h2 n hn3 hod
      omega

end OMA.R_oeis_a246052_R1_H1_R1
