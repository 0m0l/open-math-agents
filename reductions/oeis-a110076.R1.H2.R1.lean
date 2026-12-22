import OMAReductions.R_oeis_a110076_R1

namespace OMA.R_oeis_a110076_R1_H2_R1

open OMA.S_oeis_a110076

/-- Discharges `n = 6, 7, 8` (`5 < n ≤ 8`) via squarefree prime products `3 * 199 * 1249 = 745653`, `3 * 1249 * 1999 = 7490253`, and `1249 * 79999 = 99918751` with `σ₁(m) = 10^n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 8 → 0 < a n

/-- Remaining open powers of ten `8 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a110076_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 8
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a110076_R1_H2_R1
