import OMAReductions.R_oeis_a177801_R1

namespace OMA.F1A177801

open OMA.S_oeis_a177801

/-- `nth Nat.Prime i = q` once `q` is prime with exactly `i` primes below it. -/
theorem nth_val (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

theorem q67 : Nat.nth Nat.Prime 67 = 337 := nth_val 67 337 (by norm_num) (by decide +kernel)
theorem q68 : Nat.nth Nat.Prime 68 = 347 := nth_val 68 347 (by norm_num) (by decide +kernel)
theorem q69 : Nat.nth Nat.Prime 69 = 349 := nth_val 69 349 (by norm_num) (by decide +kernel)
theorem q70 : Nat.nth Nat.Prime 70 = 353 := nth_val 70 353 (by norm_num) (by decide +kernel)
theorem q71 : Nat.nth Nat.Prime 71 = 359 := nth_val 71 359 (by norm_num) (by decide +kernel)

/-- The 68th to 72nd primes `337, 347, 349, 353, 359` are all evil (binary digit sums
`4, 6, 4, 4, 6`), so `k = 67` works for every `L ≤ 5`. -/
theorem H1_holds : OMA.R_oeis_a177801_R1.H1 := by
  intro L hL
  refine ⟨67, fun i hi => ?_⟩
  have hi5 : i < 5 := by omega
  interval_cases i
  · rw [show 67 + 0 = 67 from rfl, q67]; norm_num [Evil]
  · rw [show 67 + 1 = 68 from rfl, q68]; norm_num [Evil]
  · rw [show 67 + 2 = 69 from rfl, q69]; norm_num [Evil]
  · rw [show 67 + 3 = 70 from rfl, q70]; norm_num [Evil]
  · rw [show 67 + 4 = 71 from rfl, q71]; norm_num [Evil]

end OMA.F1A177801

theorem OMA.solution : OMA.R_oeis_a177801_R1.H1 := OMA.F1A177801.H1_holds
