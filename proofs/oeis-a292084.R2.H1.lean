import OMAReductions.R_oeis_a292084_R2
import Mathlib

/-! If `p < 7` is prime then `2 * p + 1` is `5`, `7` or `11`. A factorization
`2 * p + 1 = (2 * n - 1) * q` with `n > 1` and `q` prime has `2 * n - 1 ≥ 3` and `q ≥ 2`, so
`q ≤ 3`, and none of the remaining linear equations has a solution. -/

open OMA.S_oeis_a292084 in
theorem OMA.solution : OMA.R_oeis_a292084_R2.H1 := by
  intro n hn p hgood
  obtain ⟨hp, q, hq, h⟩ := hgood
  by_contra hlt
  have hp7 : p < 7 := by omega
  have hq2 := hq.two_le
  generalize hm : 2 * n - 1 = m at h
  have hm3 : 3 ≤ m := by omega
  have hp5 : p ≤ 5 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  have hq3 : q ≤ 3 := by
    rcases Nat.lt_or_ge 3 q with hc | hc
    · have hc' : 4 ≤ q := hc
      have h12 : 3 * 4 ≤ m * q := Nat.mul_le_mul hm3 hc'
      rw [← h] at h12
      omega
    · exact hc
  interval_cases p <;> norm_num at hp <;> interval_cases q <;> omega
