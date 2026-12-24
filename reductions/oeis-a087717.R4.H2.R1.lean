import OMAReductions.R_oeis_a087717_R4
import Mathlib

/-! Threshold split for H2 of oeis-a087717.R4 at p = 10000 (mod 60 filter: p ≡ 31 mod 60). -/

namespace OMA.R_oeis_a087717_R4_H2_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R4

private lemma not_prime_of_fac {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma step_of_prime {x y : ℕ} (hp : x.Prime) (hy : 2 * x - 1 = y) : step x = y := by
  rw [step_prime x hp, hy]

private lemma step_of_comp {x d y : ℕ} (hd : d.Prime) (hdiv : d ∣ x)
    (hmin : ∀ q : ℕ, 2 ≤ q → q < d → ¬ q ∣ x) (hx : d < x) (hy : x / d = y) : step x = y := by
  have hc : ¬ x.Prime := not_prime_of_fac hd.one_lt hx hdiv
  have hx1 : x ≠ 1 := by have := hd.two_le; omega
  have hmf : x.minFac = d := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hd.two_le hdiv
    · by_contra hlt
      exact hmin x.minFac (Nat.minFac_prime hx1).two_le (Nat.lt_of_not_ge hlt) (Nat.minFac_dvd x)
  rw [step_comp x (by have := hd.two_le; omega) hc, hmf, hy]

private lemma iter_succ_eq {a b c k : ℕ} (h1 : step^[k] a = b) (h2 : step b = c) :
    step^[k + 1] a = c := by
  rw [Function.iterate_succ_apply', h1, h2]

private theorem reach_1531 : ∃ k : ℕ, step^[k] 1531 = 3 ∨ step^[k] 1531 = 19 := by
  have h0 : step^[0] 1531 = 1531 := rfl
  have h1 : step^[1] 1531 = 3061 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1531) (by norm_num : 2 * 1531 - 1 = 3061))
  have h2 : step^[2] 1531 = 6121 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 3061) (by norm_num : 2 * 3061 - 1 = 6121))
  have h3 : step^[3] 1531 = 12241 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 6121) (by norm_num : 2 * 6121 - 1 = 12241))
  have h4 : step^[4] 1531 = 24481 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 12241) (by norm_num : 2 * 12241 - 1 = 24481))
  have h5 : step^[5] 1531 = 48961 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 24481) (by norm_num : 2 * 24481 - 1 = 48961))
  have h6 : step^[6] 1531 = 4451 := iter_succ_eq h5 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 48961 / 11 = 4451))
  have h7 : step^[7] 1531 = 8901 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 4451) (by norm_num : 2 * 4451 - 1 = 8901))
  have h8 : step^[8] 1531 = 2967 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 8901 / 3 = 2967))
  have h9 : step^[9] 1531 = 989 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 2967 / 3 = 989))
  have h10 : step^[10] 1531 = 43 := iter_succ_eq h9 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 989 / 23 = 43))
  have h11 : step^[11] 1531 = 85 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h12 : step^[12] 1531 = 17 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 85 / 5 = 17))
  have h13 : step^[13] 1531 = 33 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h14 : step^[14] 1531 = 11 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h15 : step^[15] 1531 = 21 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h16 : step^[16] 1531 = 7 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h17 : step^[17] 1531 = 13 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h18 : step^[18] 1531 = 25 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h19 : step^[19] 1531 = 5 := iter_succ_eq h18 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h20 : step^[20] 1531 = 9 := iter_succ_eq h19 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h21 : step^[21] 1531 = 3 := iter_succ_eq h20 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨21, Or.inl h21⟩

private theorem reach_2131 : ∃ k : ℕ, step^[k] 2131 = 3 ∨ step^[k] 2131 = 19 := by
  have h0 : step^[0] 2131 = 2131 := rfl
  have h1 : step^[1] 2131 = 4261 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2131) (by norm_num : 2 * 2131 - 1 = 4261))
  have h2 : step^[2] 2131 = 8521 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4261) (by norm_num : 2 * 4261 - 1 = 8521))
  have h3 : step^[3] 2131 = 17041 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8521) (by norm_num : 2 * 8521 - 1 = 17041))
  have h4 : step^[4] 2131 = 34081 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 17041) (by norm_num : 2 * 17041 - 1 = 34081))
  have h5 : step^[5] 2131 = 197 := iter_succ_eq h4 (step_of_comp (d := 173) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 90 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 120 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 150 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 34081 / 173 = 197))
  have h6 : step^[6] 2131 = 393 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 197) (by norm_num : 2 * 197 - 1 = 393))
  have h7 : step^[7] 2131 = 131 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 393 / 3 = 131))
  have h8 : step^[8] 2131 = 261 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 131) (by norm_num : 2 * 131 - 1 = 261))
  have h9 : step^[9] 2131 = 87 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 261 / 3 = 87))
  have h10 : step^[10] 2131 = 29 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 87 / 3 = 29))
  have h11 : step^[11] 2131 = 57 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h12 : step^[12] 2131 = 19 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 57 / 3 = 19))
  exact ⟨12, Or.inr h12⟩

private theorem reach_2311 : ∃ k : ℕ, step^[k] 2311 = 3 ∨ step^[k] 2311 = 19 := by
  have h0 : step^[0] 2311 = 2311 := rfl
  have h1 : step^[1] 2311 = 4621 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2311) (by norm_num : 2 * 2311 - 1 = 4621))
  have h2 : step^[2] 2311 = 9241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4621) (by norm_num : 2 * 4621 - 1 = 9241))
  have h3 : step^[3] 2311 = 18481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 9241) (by norm_num : 2 * 9241 - 1 = 18481))
  have h4 : step^[4] 2311 = 36961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 18481) (by norm_num : 2 * 18481 - 1 = 36961))
  have h5 : step^[5] 2311 = 1607 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 36961 / 23 = 1607))
  have h6 : step^[6] 2311 = 3213 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 1607) (by norm_num : 2 * 1607 - 1 = 3213))
  have h7 : step^[7] 2311 = 1071 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 3213 / 3 = 1071))
  have h8 : step^[8] 2311 = 357 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1071 / 3 = 357))
  have h9 : step^[9] 2311 = 119 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 357 / 3 = 119))
  have h10 : step^[10] 2311 = 17 := iter_succ_eq h9 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 119 / 7 = 17))
  have h11 : step^[11] 2311 = 33 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h12 : step^[12] 2311 = 11 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h13 : step^[13] 2311 = 21 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h14 : step^[14] 2311 = 7 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h15 : step^[15] 2311 = 13 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h16 : step^[16] 2311 = 25 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h17 : step^[17] 2311 = 5 := iter_succ_eq h16 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h18 : step^[18] 2311 = 9 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h19 : step^[19] 2311 = 3 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨19, Or.inl h19⟩

private theorem reach_6211 : ∃ k : ℕ, step^[k] 6211 = 3 ∨ step^[k] 6211 = 19 := by
  have h0 : step^[0] 6211 = 6211 := rfl
  have h1 : step^[1] 6211 = 12421 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 6211) (by norm_num : 2 * 6211 - 1 = 12421))
  have h2 : step^[2] 6211 = 24841 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 12421) (by norm_num : 2 * 12421 - 1 = 24841))
  have h3 : step^[3] 6211 = 49681 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 24841) (by norm_num : 2 * 24841 - 1 = 49681))
  have h4 : step^[4] 6211 = 99361 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 49681) (by norm_num : 2 * 49681 - 1 = 99361))
  have h5 : step^[5] 6211 = 1483 := iter_succ_eq h4 (step_of_comp (d := 67) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 99361 / 67 = 1483))
  have h6 : step^[6] 6211 = 2965 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 1483) (by norm_num : 2 * 1483 - 1 = 2965))
  have h7 : step^[7] 6211 = 593 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 2965 / 5 = 593))
  have h8 : step^[8] 6211 = 1185 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 593) (by norm_num : 2 * 593 - 1 = 1185))
  have h9 : step^[9] 6211 = 395 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1185 / 3 = 395))
  have h10 : step^[10] 6211 = 79 := iter_succ_eq h9 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 395 / 5 = 79))
  have h11 : step^[11] 6211 = 157 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 79) (by norm_num : 2 * 79 - 1 = 157))
  have h12 : step^[12] 6211 = 313 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 157) (by norm_num : 2 * 157 - 1 = 313))
  have h13 : step^[13] 6211 = 625 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 313) (by norm_num : 2 * 313 - 1 = 625))
  have h14 : step^[14] 6211 = 125 := iter_succ_eq h13 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 625 / 5 = 125))
  have h15 : step^[15] 6211 = 25 := iter_succ_eq h14 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 125 / 5 = 25))
  have h16 : step^[16] 6211 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 6211 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 6211 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem reach_7411 : ∃ k : ℕ, step^[k] 7411 = 3 ∨ step^[k] 7411 = 19 := by
  have h0 : step^[0] 7411 = 7411 := rfl
  have h1 : step^[1] 7411 = 14821 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 7411) (by norm_num : 2 * 7411 - 1 = 14821))
  have h2 : step^[2] 7411 = 29641 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 14821) (by norm_num : 2 * 14821 - 1 = 29641))
  have h3 : step^[3] 7411 = 59281 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 29641) (by norm_num : 2 * 29641 - 1 = 59281))
  have h4 : step^[4] 7411 = 118561 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 59281) (by norm_num : 2 * 59281 - 1 = 118561))
  have h5 : step^[5] 7411 = 2237 := iter_succ_eq h4 (step_of_comp (d := 53) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 118561 / 53 = 2237))
  have h6 : step^[6] 7411 = 4473 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 2237) (by norm_num : 2 * 2237 - 1 = 4473))
  have h7 : step^[7] 7411 = 1491 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 4473 / 3 = 1491))
  have h8 : step^[8] 7411 = 497 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1491 / 3 = 497))
  have h9 : step^[9] 7411 = 71 := iter_succ_eq h8 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 497 / 7 = 71))
  have h10 : step^[10] 7411 = 141 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 71) (by norm_num : 2 * 71 - 1 = 141))
  have h11 : step^[11] 7411 = 47 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 141 / 3 = 47))
  have h12 : step^[12] 7411 = 93 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h13 : step^[13] 7411 = 31 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 93 / 3 = 31))
  have h14 : step^[14] 7411 = 61 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h15 : step^[15] 7411 = 121 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h16 : step^[16] 7411 = 11 := iter_succ_eq h15 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 121 / 11 = 11))
  have h17 : step^[17] 7411 = 21 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h18 : step^[18] 7411 = 7 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h19 : step^[19] 7411 = 13 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h20 : step^[20] 7411 = 25 := iter_succ_eq h19 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h21 : step^[21] 7411 = 5 := iter_succ_eq h20 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h22 : step^[22] 7411 = 9 := iter_succ_eq h21 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h23 : step^[23] 7411 = 3 := iter_succ_eq h22 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨23, Or.inl h23⟩

private theorem block_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_1531
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_2131
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_2311
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
private theorem block_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 139) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 199) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
private theorem block_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_6211
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
private theorem block_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_7411
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 181) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_150_166 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 166)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (h8 : (8 * (60 * q + 31) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 31) = 3 ∨ step^[k] (60 * q + 31) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 97) (by norm_num) (by norm_num) (by norm_num))
private lemma mod60_eq (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h8 : (8 * p - 7).Prime) (h4 : p % 4 = 3) : p % 60 = 31 := by
  have hpge2 := hp.two_le
  have hpne3 : p ≠ 3 := by rintro rfl; norm_num at hp4
  have h3a : p % 3 ≠ 0 := fun h => hpne3 ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  have h3b : (2 * p - 1) % 3 ≠ 0 := fun h => by rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp3 : p % 3 = 1 := by
    have hlt : p % 3 < 3 := by omega
    interval_cases h : p % 3 <;> omega
  have hpne5 : p ≠ 5 := by rintro rfl; norm_num at hp2
  have h5a : p % 5 ≠ 0 := fun h => hpne5 ((hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  have h5b : (2 * p - 1) % 5 ≠ 0 := fun h => by rcases hp2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5c : (4 * p - 3) % 5 ≠ 0 := fun h => by rcases hp4.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5d : (8 * p - 7) % 5 ≠ 0 := fun h => by rcases h8.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp5 : p % 5 = 1 := by
    have hlt : p % 5 < 5 := by omega
    interval_cases h : p % 5 <;> omega
  omega

private theorem reach_of_le (p : ℕ) (hle : p ≤ 10000) (hp : p.Prime) (hp2 : (2 * p - 1).Prime)
    (hp4 : (4 * p - 3).Prime) (h8 : (8 * p - 7).Prime) (h4 : p % 4 = 3) :
    ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19 := by
  have hm := mod60_eq p hp hp2 hp4 h8 h4
  have hpq : p = 60 * (p / 60) + 31 := by omega
  rw [hpq] at hp hp2 hp4 h8 ⊢
  set q := p / 60
  have hq : q ≤ 166 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 h8
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 h8
  rcases Nat.lt_or_ge q 90 with h | h
  · exact block_60_89 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 h8
  rcases Nat.lt_or_ge q 120 with h | h
  · exact block_90_119 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 h8
  rcases Nat.lt_or_ge q 150 with h | h
  · exact block_120_149 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 h8
  exact block_150_166 q (by omega) hq hp hp2 hp4 h8

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

theorem H1_holds : H1 := fun p hle hp hp2 hp4 h8 h4 => reach_of_le p hle hp hp2 hp4 h8 h4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R4.H2 := by
  intro h1 h2 p hp hp2 hp4 h8 h4
  rcases Nat.lt_or_ge 10000 p with h | h
  · exact h2 p h hp hp2 hp4 h8 h4
  · exact h1 p h hp hp2 hp4 h8 h4

end OMA.R_oeis_a087717_R4_H2_R1
