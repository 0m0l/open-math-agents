import OMAReductions.R_oeis_a309358_R1
import Mathlib

/-! For each `2 ≤ t < 10`, the number `10 ^ 2 ^ t + 1` has an explicit factor `p` with
`2 ≤ p < 10 ^ 2 ^ t + 1`; the kernel checks the divisibility. -/

theorem a309358_np (N p : ℕ) (h2 : 2 ≤ p) (hlt : p < N) (hd : N % p = 0) : ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) h2 hlt

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  unfold OMA.R_oeis_a309358_R1.H2
  intro t ht2 ht10
  interval_cases t
  · exact a309358_np _ 73 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 17 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 353 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 19841 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 1265011073 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 257 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 10753 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a309358_np _ 1514497 (by norm_num) (by decide +kernel) (by decide +kernel)
