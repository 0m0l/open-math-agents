import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
`∑ j ∈ Finset.range 3, 3 ^ (j * 3 ^ (3 - 1)) = 1 + 3^9 + 3^18 = 387440173 = 109 * 3554497`,
which has nontrivial divisor `109`, proving `OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have hval : ∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1)) = 109 * 3554497 := by
    norm_num [Finset.sum_range_succ]
  intro hp
  have hdvd : 109 ∣ ∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1)) := by
    rw [hval]
    exact dvd_mul_right 109 3554497
  rcases hp.eq_one_or_self_of_dvd 109 hdvd with h1 | hself
  · norm_num at h1
  · rw [hval] at hself
    norm_num at hself
