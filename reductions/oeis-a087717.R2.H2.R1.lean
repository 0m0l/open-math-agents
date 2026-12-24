import OMAReductions.R_oeis_a087717_R2
import Mathlib

/-! Threshold split for H2 of oeis-a087717.R2 at p = 5000 (mod 30 filter: p = 2 or p % 30 ∈ {1, 19}). -/

namespace OMA.R_oeis_a087717_R2_H2_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R2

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

private theorem orbit_2 : ∃ k : ℕ, (step^[k]) 2 = 3 ∨ (step^[k]) 2 = 19 := by
  have h0 : (step^[0]) 2 = 2 := rfl
  have h1 : (step^[1]) 2 = 3 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2) (by norm_num : 2 * 2 - 1 = 3))
  exact ⟨1, Or.inl h1⟩

private theorem orbit_331 : ∃ k : ℕ, (step^[k]) 331 = 3 ∨ (step^[k]) 331 = 19 := by
  have h0 : (step^[0]) 331 = 331 := rfl
  have h1 : (step^[1]) 331 = 661 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 331) (by norm_num : 2 * 331 - 1 = 661))
  have h2 : (step^[2]) 331 = 1321 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 661) (by norm_num : 2 * 661 - 1 = 1321))
  have h3 : (step^[3]) 331 = 2641 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1321) (by norm_num : 2 * 1321 - 1 = 2641))
  have h4 : (step^[4]) 331 = 139 := iter_succ_eq h3 (step_of_comp (d := 19) (by norm_num : Nat.Prime 19) (by norm_num : 19 ∣ 2641) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 19 < 2641) (by norm_num : 2641 / 19 = 139))
  have h5 : (step^[5]) 331 = 277 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 139) (by norm_num : 2 * 139 - 1 = 277))
  have h6 : (step^[6]) 331 = 553 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 277) (by norm_num : 2 * 277 - 1 = 553))
  have h7 : (step^[7]) 331 = 79 := iter_succ_eq h6 (step_of_comp (d := 7) (by norm_num : Nat.Prime 7) (by norm_num : 7 ∣ 553) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 7 < 553) (by norm_num : 553 / 7 = 79))
  have h8 : (step^[8]) 331 = 157 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 79) (by norm_num : 2 * 79 - 1 = 157))
  have h9 : (step^[9]) 331 = 313 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 157) (by norm_num : 2 * 157 - 1 = 313))
  have h10 : (step^[10]) 331 = 625 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 313) (by norm_num : 2 * 313 - 1 = 625))
  have h11 : (step^[11]) 331 = 125 := iter_succ_eq h10 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 625) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 625) (by norm_num : 625 / 5 = 125))
  have h12 : (step^[12]) 331 = 25 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 125) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 125) (by norm_num : 125 / 5 = 25))
  have h13 : (step^[13]) 331 = 5 := iter_succ_eq h12 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h14 : (step^[14]) 331 = 9 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h15 : (step^[15]) 331 = 3 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨15, Or.inl h15⟩

private theorem orbit_1531 : ∃ k : ℕ, (step^[k]) 1531 = 3 ∨ (step^[k]) 1531 = 19 := by
  have h0 : (step^[0]) 1531 = 1531 := rfl
  have h1 : (step^[1]) 1531 = 3061 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1531) (by norm_num : 2 * 1531 - 1 = 3061))
  have h2 : (step^[2]) 1531 = 6121 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 3061) (by norm_num : 2 * 3061 - 1 = 6121))
  have h3 : (step^[3]) 1531 = 12241 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 6121) (by norm_num : 2 * 6121 - 1 = 12241))
  have h4 : (step^[4]) 1531 = 24481 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 12241) (by norm_num : 2 * 12241 - 1 = 24481))
  have h5 : (step^[5]) 1531 = 48961 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 24481) (by norm_num : 2 * 24481 - 1 = 48961))
  have h6 : (step^[6]) 1531 = 4451 := iter_succ_eq h5 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 48961) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 48961) (by norm_num : 48961 / 11 = 4451))
  have h7 : (step^[7]) 1531 = 8901 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 4451) (by norm_num : 2 * 4451 - 1 = 8901))
  have h8 : (step^[8]) 1531 = 2967 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 8901) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 8901) (by norm_num : 8901 / 3 = 2967))
  have h9 : (step^[9]) 1531 = 989 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 2967) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 2967) (by norm_num : 2967 / 3 = 989))
  have h10 : (step^[10]) 1531 = 43 := iter_succ_eq h9 (step_of_comp (d := 23) (by norm_num : Nat.Prime 23) (by norm_num : 23 ∣ 989) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 23 < 989) (by norm_num : 989 / 23 = 43))
  have h11 : (step^[11]) 1531 = 85 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h12 : (step^[12]) 1531 = 17 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 85) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 85) (by norm_num : 85 / 5 = 17))
  have h13 : (step^[13]) 1531 = 33 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h14 : (step^[14]) 1531 = 11 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h15 : (step^[15]) 1531 = 21 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h16 : (step^[16]) 1531 = 7 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h17 : (step^[17]) 1531 = 13 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h18 : (step^[18]) 1531 = 25 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h19 : (step^[19]) 1531 = 5 := iter_succ_eq h18 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h20 : (step^[20]) 1531 = 9 := iter_succ_eq h19 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h21 : (step^[21]) 1531 = 3 := iter_succ_eq h20 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨21, Or.inl h21⟩

private theorem orbit_2131 : ∃ k : ℕ, (step^[k]) 2131 = 3 ∨ (step^[k]) 2131 = 19 := by
  have h0 : (step^[0]) 2131 = 2131 := rfl
  have h1 : (step^[1]) 2131 = 4261 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2131) (by norm_num : 2 * 2131 - 1 = 4261))
  have h2 : (step^[2]) 2131 = 8521 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4261) (by norm_num : 2 * 4261 - 1 = 8521))
  have h3 : (step^[3]) 2131 = 17041 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8521) (by norm_num : 2 * 8521 - 1 = 17041))
  have h4 : (step^[4]) 2131 = 34081 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 17041) (by norm_num : 2 * 17041 - 1 = 34081))
  have h5 : (step^[5]) 2131 = 197 := iter_succ_eq h4 (step_of_comp (d := 173) (by norm_num : Nat.Prime 173) (by norm_num : 173 ∣ 34081) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 173 < 34081) (by norm_num : 34081 / 173 = 197))
  have h6 : (step^[6]) 2131 = 393 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 197) (by norm_num : 2 * 197 - 1 = 393))
  have h7 : (step^[7]) 2131 = 131 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 393) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 393) (by norm_num : 393 / 3 = 131))
  have h8 : (step^[8]) 2131 = 261 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 131) (by norm_num : 2 * 131 - 1 = 261))
  have h9 : (step^[9]) 2131 = 87 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 261) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 261) (by norm_num : 261 / 3 = 87))
  have h10 : (step^[10]) 2131 = 29 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 87) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 87) (by norm_num : 87 / 3 = 29))
  have h11 : (step^[11]) 2131 = 57 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h12 : (step^[12]) 2131 = 19 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 57) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 57) (by norm_num : 57 / 3 = 19))
  exact ⟨12, Or.inr h12⟩

private theorem orbit_2311 : ∃ k : ℕ, (step^[k]) 2311 = 3 ∨ (step^[k]) 2311 = 19 := by
  have h0 : (step^[0]) 2311 = 2311 := rfl
  have h1 : (step^[1]) 2311 = 4621 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2311) (by norm_num : 2 * 2311 - 1 = 4621))
  have h2 : (step^[2]) 2311 = 9241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4621) (by norm_num : 2 * 4621 - 1 = 9241))
  have h3 : (step^[3]) 2311 = 18481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 9241) (by norm_num : 2 * 9241 - 1 = 18481))
  have h4 : (step^[4]) 2311 = 36961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 18481) (by norm_num : 2 * 18481 - 1 = 36961))
  have h5 : (step^[5]) 2311 = 1607 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num : Nat.Prime 23) (by norm_num : 23 ∣ 36961) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 23 < 36961) (by norm_num : 36961 / 23 = 1607))
  have h6 : (step^[6]) 2311 = 3213 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 1607) (by norm_num : 2 * 1607 - 1 = 3213))
  have h7 : (step^[7]) 2311 = 1071 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 3213) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 3213) (by norm_num : 3213 / 3 = 1071))
  have h8 : (step^[8]) 2311 = 357 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1071) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1071) (by norm_num : 1071 / 3 = 357))
  have h9 : (step^[9]) 2311 = 119 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 357) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 357) (by norm_num : 357 / 3 = 119))
  have h10 : (step^[10]) 2311 = 17 := iter_succ_eq h9 (step_of_comp (d := 7) (by norm_num : Nat.Prime 7) (by norm_num : 7 ∣ 119) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 7 < 119) (by norm_num : 119 / 7 = 17))
  have h11 : (step^[11]) 2311 = 33 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h12 : (step^[12]) 2311 = 11 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h13 : (step^[13]) 2311 = 21 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h14 : (step^[14]) 2311 = 7 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h15 : (step^[15]) 2311 = 13 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h16 : (step^[16]) 2311 = 25 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h17 : (step^[17]) 2311 = 5 := iter_succ_eq h16 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h18 : (step^[18]) 2311 = 9 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h19 : (step^[19]) 2311 = 3 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨19, Or.inl h19⟩

private theorem orbit_2791 : ∃ k : ℕ, (step^[k]) 2791 = 3 ∨ (step^[k]) 2791 = 19 := by
  have h0 : (step^[0]) 2791 = 2791 := rfl
  have h1 : (step^[1]) 2791 = 5581 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2791) (by norm_num : 2 * 2791 - 1 = 5581))
  have h2 : (step^[2]) 2791 = 11161 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 5581) (by norm_num : 2 * 5581 - 1 = 11161))
  have h3 : (step^[3]) 2791 = 22321 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 11161) (by norm_num : 2 * 11161 - 1 = 22321))
  have h4 : (step^[4]) 2791 = 1717 := iter_succ_eq h3 (step_of_comp (d := 13) (by norm_num : Nat.Prime 13) (by norm_num : 13 ∣ 22321) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 13 < 22321) (by norm_num : 22321 / 13 = 1717))
  have h5 : (step^[5]) 2791 = 101 := iter_succ_eq h4 (step_of_comp (d := 17) (by norm_num : Nat.Prime 17) (by norm_num : 17 ∣ 1717) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 17 < 1717) (by norm_num : 1717 / 17 = 101))
  have h6 : (step^[6]) 2791 = 201 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 101) (by norm_num : 2 * 101 - 1 = 201))
  have h7 : (step^[7]) 2791 = 67 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 201) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 201) (by norm_num : 201 / 3 = 67))
  have h8 : (step^[8]) 2791 = 133 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 67) (by norm_num : 2 * 67 - 1 = 133))
  have h9 : (step^[9]) 2791 = 19 := iter_succ_eq h8 (step_of_comp (d := 7) (by norm_num : Nat.Prime 7) (by norm_num : 7 ∣ 133) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 7 < 133) (by norm_num : 133 / 7 = 19))
  exact ⟨9, Or.inr h9⟩

private theorem orbit_3061 : ∃ k : ℕ, (step^[k]) 3061 = 3 ∨ (step^[k]) 3061 = 19 := by
  have h0 : (step^[0]) 3061 = 3061 := rfl
  have h1 : (step^[1]) 3061 = 6121 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3061) (by norm_num : 2 * 3061 - 1 = 6121))
  have h2 : (step^[2]) 3061 = 12241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6121) (by norm_num : 2 * 6121 - 1 = 12241))
  have h3 : (step^[3]) 3061 = 24481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12241) (by norm_num : 2 * 12241 - 1 = 24481))
  have h4 : (step^[4]) 3061 = 48961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 24481) (by norm_num : 2 * 24481 - 1 = 48961))
  have h5 : (step^[5]) 3061 = 4451 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 48961) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 48961) (by norm_num : 48961 / 11 = 4451))
  have h6 : (step^[6]) 3061 = 8901 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 4451) (by norm_num : 2 * 4451 - 1 = 8901))
  have h7 : (step^[7]) 3061 = 2967 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 8901) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 8901) (by norm_num : 8901 / 3 = 2967))
  have h8 : (step^[8]) 3061 = 989 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 2967) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 2967) (by norm_num : 2967 / 3 = 989))
  have h9 : (step^[9]) 3061 = 43 := iter_succ_eq h8 (step_of_comp (d := 23) (by norm_num : Nat.Prime 23) (by norm_num : 23 ∣ 989) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 23 < 989) (by norm_num : 989 / 23 = 43))
  have h10 : (step^[10]) 3061 = 85 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h11 : (step^[11]) 3061 = 17 := iter_succ_eq h10 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 85) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 85) (by norm_num : 85 / 5 = 17))
  have h12 : (step^[12]) 3061 = 33 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h13 : (step^[13]) 3061 = 11 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h14 : (step^[14]) 3061 = 21 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h15 : (step^[15]) 3061 = 7 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h16 : (step^[16]) 3061 = 13 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h17 : (step^[17]) 3061 = 25 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h18 : (step^[18]) 3061 = 5 := iter_succ_eq h17 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h19 : (step^[19]) 3061 = 9 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h20 : (step^[20]) 3061 = 3 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨20, Or.inl h20⟩

private theorem orbit_3181 : ∃ k : ℕ, (step^[k]) 3181 = 3 ∨ (step^[k]) 3181 = 19 := by
  have h0 : (step^[0]) 3181 = 3181 := rfl
  have h1 : (step^[1]) 3181 = 6361 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3181) (by norm_num : 2 * 3181 - 1 = 6361))
  have h2 : (step^[2]) 3181 = 12721 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6361) (by norm_num : 2 * 6361 - 1 = 12721))
  have h3 : (step^[3]) 3181 = 25441 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12721) (by norm_num : 2 * 12721 - 1 = 25441))
  have h4 : (step^[4]) 3181 = 1957 := iter_succ_eq h3 (step_of_comp (d := 13) (by norm_num : Nat.Prime 13) (by norm_num : 13 ∣ 25441) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 13 < 25441) (by norm_num : 25441 / 13 = 1957))
  have h5 : (step^[5]) 3181 = 103 := iter_succ_eq h4 (step_of_comp (d := 19) (by norm_num : Nat.Prime 19) (by norm_num : 19 ∣ 1957) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 19 < 1957) (by norm_num : 1957 / 19 = 103))
  have h6 : (step^[6]) 3181 = 205 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 103) (by norm_num : 2 * 103 - 1 = 205))
  have h7 : (step^[7]) 3181 = 41 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 205) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 205) (by norm_num : 205 / 5 = 41))
  have h8 : (step^[8]) 3181 = 81 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 41) (by norm_num : 2 * 41 - 1 = 81))
  have h9 : (step^[9]) 3181 = 27 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 81) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 81) (by norm_num : 81 / 3 = 27))
  have h10 : (step^[10]) 3181 = 9 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 27) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 27) (by norm_num : 27 / 3 = 9))
  have h11 : (step^[11]) 3181 = 3 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨11, Or.inl h11⟩

private theorem orbit_4231 : ∃ k : ℕ, (step^[k]) 4231 = 3 ∨ (step^[k]) 4231 = 19 := by
  have h0 : (step^[0]) 4231 = 4231 := rfl
  have h1 : (step^[1]) 4231 = 8461 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4231) (by norm_num : 2 * 4231 - 1 = 8461))
  have h2 : (step^[2]) 4231 = 16921 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8461) (by norm_num : 2 * 8461 - 1 = 16921))
  have h3 : (step^[3]) 4231 = 33841 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 16921) (by norm_num : 2 * 16921 - 1 = 33841))
  have h4 : (step^[4]) 4231 = 787 := iter_succ_eq h3 (step_of_comp (d := 43) (by norm_num : Nat.Prime 43) (by norm_num : 43 ∣ 33841) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 43 < 33841) (by norm_num : 33841 / 43 = 787))
  have h5 : (step^[5]) 4231 = 1573 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 787) (by norm_num : 2 * 787 - 1 = 1573))
  have h6 : (step^[6]) 4231 = 143 := iter_succ_eq h5 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 1573) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 1573) (by norm_num : 1573 / 11 = 143))
  have h7 : (step^[7]) 4231 = 13 := iter_succ_eq h6 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 143) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 143) (by norm_num : 143 / 11 = 13))
  have h8 : (step^[8]) 4231 = 25 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h9 : (step^[9]) 4231 = 5 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h10 : (step^[10]) 4231 = 9 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h11 : (step^[11]) 4231 = 3 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨11, Or.inl h11⟩

private theorem orbit_4261 : ∃ k : ℕ, (step^[k]) 4261 = 3 ∨ (step^[k]) 4261 = 19 := by
  have h0 : (step^[0]) 4261 = 4261 := rfl
  have h1 : (step^[1]) 4261 = 8521 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4261) (by norm_num : 2 * 4261 - 1 = 8521))
  have h2 : (step^[2]) 4261 = 17041 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8521) (by norm_num : 2 * 8521 - 1 = 17041))
  have h3 : (step^[3]) 4261 = 34081 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 17041) (by norm_num : 2 * 17041 - 1 = 34081))
  have h4 : (step^[4]) 4261 = 197 := iter_succ_eq h3 (step_of_comp (d := 173) (by norm_num : Nat.Prime 173) (by norm_num : 173 ∣ 34081) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 173 < 34081) (by norm_num : 34081 / 173 = 197))
  have h5 : (step^[5]) 4261 = 393 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 197) (by norm_num : 2 * 197 - 1 = 393))
  have h6 : (step^[6]) 4261 = 131 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 393) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 393) (by norm_num : 393 / 3 = 131))
  have h7 : (step^[7]) 4261 = 261 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 131) (by norm_num : 2 * 131 - 1 = 261))
  have h8 : (step^[8]) 4261 = 87 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 261) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 261) (by norm_num : 261 / 3 = 87))
  have h9 : (step^[9]) 4261 = 29 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 87) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 87) (by norm_num : 87 / 3 = 29))
  have h10 : (step^[10]) 4261 = 57 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h11 : (step^[11]) 4261 = 19 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 57) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 57) (by norm_num : 57 / 3 = 19))
  exact ⟨11, Or.inr h11⟩

private theorem orbit_4621 : ∃ k : ℕ, (step^[k]) 4621 = 3 ∨ (step^[k]) 4621 = 19 := by
  have h0 : (step^[0]) 4621 = 4621 := rfl
  have h1 : (step^[1]) 4621 = 9241 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4621) (by norm_num : 2 * 4621 - 1 = 9241))
  have h2 : (step^[2]) 4621 = 18481 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9241) (by norm_num : 2 * 9241 - 1 = 18481))
  have h3 : (step^[3]) 4621 = 36961 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 18481) (by norm_num : 2 * 18481 - 1 = 36961))
  have h4 : (step^[4]) 4621 = 1607 := iter_succ_eq h3 (step_of_comp (d := 23) (by norm_num : Nat.Prime 23) (by norm_num : 23 ∣ 36961) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 23 < 36961) (by norm_num : 36961 / 23 = 1607))
  have h5 : (step^[5]) 4621 = 3213 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 1607) (by norm_num : 2 * 1607 - 1 = 3213))
  have h6 : (step^[6]) 4621 = 1071 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 3213) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 3213) (by norm_num : 3213 / 3 = 1071))
  have h7 : (step^[7]) 4621 = 357 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1071) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1071) (by norm_num : 1071 / 3 = 357))
  have h8 : (step^[8]) 4621 = 119 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 357) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 357) (by norm_num : 357 / 3 = 119))
  have h9 : (step^[9]) 4621 = 17 := iter_succ_eq h8 (step_of_comp (d := 7) (by norm_num : Nat.Prime 7) (by norm_num : 7 ∣ 119) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 7 < 119) (by norm_num : 119 / 7 = 17))
  have h10 : (step^[10]) 4621 = 33 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h11 : (step^[11]) 4621 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h12 : (step^[12]) 4621 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : (step^[13]) 4621 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h14 : (step^[14]) 4621 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : (step^[15]) 4621 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : (step^[16]) 4621 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h17 : (step^[17]) 4621 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : (step^[18]) 4621 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem orbit_4861 : ∃ k : ℕ, (step^[k]) 4861 = 3 ∨ (step^[k]) 4861 = 19 := by
  have h0 : (step^[0]) 4861 = 4861 := rfl
  have h1 : (step^[1]) 4861 = 9721 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4861) (by norm_num : 2 * 4861 - 1 = 9721))
  have h2 : (step^[2]) 4861 = 19441 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9721) (by norm_num : 2 * 9721 - 1 = 19441))
  have h3 : (step^[3]) 4861 = 38881 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 19441) (by norm_num : 2 * 19441 - 1 = 38881))
  have h4 : (step^[4]) 4861 = 659 := iter_succ_eq h3 (step_of_comp (d := 59) (by norm_num : Nat.Prime 59) (by norm_num : 59 ∣ 38881) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 59 < 38881) (by norm_num : 38881 / 59 = 659))
  have h5 : (step^[5]) 4861 = 1317 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 659) (by norm_num : 2 * 659 - 1 = 1317))
  have h6 : (step^[6]) 4861 = 439 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1317) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1317) (by norm_num : 1317 / 3 = 439))
  have h7 : (step^[7]) 4861 = 877 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h8 : (step^[8]) 4861 = 1753 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h9 : (step^[9]) 4861 = 3505 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h10 : (step^[10]) 4861 = 701 := iter_succ_eq h9 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 3505) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 3505) (by norm_num : 3505 / 5 = 701))
  have h11 : (step^[11]) 4861 = 1401 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h12 : (step^[12]) 4861 = 467 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1401) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1401) (by norm_num : 1401 / 3 = 467))
  have h13 : (step^[13]) 4861 = 933 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h14 : (step^[14]) 4861 = 311 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 933) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 933) (by norm_num : 933 / 3 = 311))
  have h15 : (step^[15]) 4861 = 621 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h16 : (step^[16]) 4861 = 207 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 621) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 621) (by norm_num : 621 / 3 = 207))
  have h17 : (step^[17]) 4861 = 69 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 207) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 207) (by norm_num : 207 / 3 = 69))
  have h18 : (step^[18]) 4861 = 23 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 69) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 69) (by norm_num : 69 / 3 = 23))
  have h19 : (step^[19]) 4861 = 45 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h20 : (step^[20]) 4861 = 15 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 45) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 45) (by norm_num : 45 / 3 = 15))
  have h21 : (step^[21]) 4861 = 5 := iter_succ_eq h20 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 15) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 15) (by norm_num : 15 / 3 = 5))
  have h22 : (step^[22]) 4861 = 9 := iter_succ_eq h21 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h23 : (step^[23]) 4861 = 3 := iter_succ_eq h22 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨23, Or.inl h23⟩

private theorem orbit_4951 : ∃ k : ℕ, (step^[k]) 4951 = 3 ∨ (step^[k]) 4951 = 19 := by
  have h0 : (step^[0]) 4951 = 4951 := rfl
  have h1 : (step^[1]) 4951 = 9901 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4951) (by norm_num : 2 * 4951 - 1 = 9901))
  have h2 : (step^[2]) 4951 = 19801 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9901) (by norm_num : 2 * 9901 - 1 = 19801))
  have h3 : (step^[3]) 4951 = 39601 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 19801) (by norm_num : 2 * 19801 - 1 = 39601))
  have h4 : (step^[4]) 4951 = 199 := iter_succ_eq h3 (step_of_comp (d := 199) (by norm_num : Nat.Prime 199) (by norm_num : 199 ∣ 39601) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 199 < 39601) (by norm_num : 39601 / 199 = 199))
  have h5 : (step^[5]) 4951 = 397 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 199) (by norm_num : 2 * 199 - 1 = 397))
  have h6 : (step^[6]) 4951 = 793 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 397) (by norm_num : 2 * 397 - 1 = 793))
  have h7 : (step^[7]) 4951 = 61 := iter_succ_eq h6 (step_of_comp (d := 13) (by norm_num : Nat.Prime 13) (by norm_num : 13 ∣ 793) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 13 < 793) (by norm_num : 793 / 13 = 61))
  have h8 : (step^[8]) 4951 = 121 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h9 : (step^[9]) 4951 = 11 := iter_succ_eq h8 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 121) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 121) (by norm_num : 121 / 11 = 11))
  have h10 : (step^[10]) 4951 = 21 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h11 : (step^[11]) 4951 = 7 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h12 : (step^[12]) 4951 = 13 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h13 : (step^[13]) 4951 = 25 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h14 : (step^[14]) 4951 = 5 := iter_succ_eq h13 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h15 : (step^[15]) 4951 = 9 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h16 : (step^[16]) 4951 = 3 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨16, Or.inl h16⟩

private theorem orbit_19 : ∃ k : ℕ, (step^[k]) 19 = 3 ∨ (step^[k]) 19 = 19 := by
  have h0 : (step^[0]) 19 = 19 := rfl
  exact ⟨0, Or.inr h0⟩

private theorem orbit_79 : ∃ k : ℕ, (step^[k]) 79 = 3 ∨ (step^[k]) 79 = 19 := by
  have h0 : (step^[0]) 79 = 79 := rfl
  have h1 : (step^[1]) 79 = 157 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 79) (by norm_num : 2 * 79 - 1 = 157))
  have h2 : (step^[2]) 79 = 313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 157) (by norm_num : 2 * 157 - 1 = 313))
  have h3 : (step^[3]) 79 = 625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 313) (by norm_num : 2 * 313 - 1 = 625))
  have h4 : (step^[4]) 79 = 125 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 625) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 625) (by norm_num : 625 / 5 = 125))
  have h5 : (step^[5]) 79 = 25 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 125) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 125) (by norm_num : 125 / 5 = 25))
  have h6 : (step^[6]) 79 = 5 := iter_succ_eq h5 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h7 : (step^[7]) 79 = 9 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h8 : (step^[8]) 79 = 3 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨8, Or.inl h8⟩

private theorem orbit_439 : ∃ k : ℕ, (step^[k]) 439 = 3 ∨ (step^[k]) 439 = 19 := by
  have h0 : (step^[0]) 439 = 439 := rfl
  have h1 : (step^[1]) 439 = 877 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h2 : (step^[2]) 439 = 1753 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h3 : (step^[3]) 439 = 3505 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h4 : (step^[4]) 439 = 701 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 3505) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 3505) (by norm_num : 3505 / 5 = 701))
  have h5 : (step^[5]) 439 = 1401 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h6 : (step^[6]) 439 = 467 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1401) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1401) (by norm_num : 1401 / 3 = 467))
  have h7 : (step^[7]) 439 = 933 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h8 : (step^[8]) 439 = 311 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 933) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 933) (by norm_num : 933 / 3 = 311))
  have h9 : (step^[9]) 439 = 621 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h10 : (step^[10]) 439 = 207 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 621) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 621) (by norm_num : 621 / 3 = 207))
  have h11 : (step^[11]) 439 = 69 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 207) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 207) (by norm_num : 207 / 3 = 69))
  have h12 : (step^[12]) 439 = 23 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 69) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 69) (by norm_num : 69 / 3 = 23))
  have h13 : (step^[13]) 439 = 45 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h14 : (step^[14]) 439 = 15 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 45) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 45) (by norm_num : 45 / 3 = 15))
  have h15 : (step^[15]) 439 = 5 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 15) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 15) (by norm_num : 15 / 3 = 5))
  have h16 : (step^[16]) 439 = 9 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h17 : (step^[17]) 439 = 3 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨17, Or.inl h17⟩

private theorem orbit_499 : ∃ k : ℕ, (step^[k]) 499 = 3 ∨ (step^[k]) 499 = 19 := by
  have h0 : (step^[0]) 499 = 499 := rfl
  have h1 : (step^[1]) 499 = 997 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 499) (by norm_num : 2 * 499 - 1 = 997))
  have h2 : (step^[2]) 499 = 1993 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 997) (by norm_num : 2 * 997 - 1 = 1993))
  have h3 : (step^[3]) 499 = 3985 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1993) (by norm_num : 2 * 1993 - 1 = 3985))
  have h4 : (step^[4]) 499 = 797 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 3985) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 3985) (by norm_num : 3985 / 5 = 797))
  have h5 : (step^[5]) 499 = 1593 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 797) (by norm_num : 2 * 797 - 1 = 1593))
  have h6 : (step^[6]) 499 = 531 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1593) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1593) (by norm_num : 1593 / 3 = 531))
  have h7 : (step^[7]) 499 = 177 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 531) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 531) (by norm_num : 531 / 3 = 177))
  have h8 : (step^[8]) 499 = 59 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 177) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 177) (by norm_num : 177 / 3 = 59))
  have h9 : (step^[9]) 499 = 117 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 59) (by norm_num : 2 * 59 - 1 = 117))
  have h10 : (step^[10]) 499 = 39 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 117) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 117) (by norm_num : 117 / 3 = 39))
  have h11 : (step^[11]) 499 = 13 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 39) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 39) (by norm_num : 39 / 3 = 13))
  have h12 : (step^[12]) 499 = 25 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h13 : (step^[13]) 499 = 5 := iter_succ_eq h12 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h14 : (step^[14]) 499 = 9 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h15 : (step^[15]) 499 = 3 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨15, Or.inl h15⟩

private theorem orbit_619 : ∃ k : ℕ, (step^[k]) 619 = 3 ∨ (step^[k]) 619 = 19 := by
  have h0 : (step^[0]) 619 = 619 := rfl
  have h1 : (step^[1]) 619 = 1237 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 619) (by norm_num : 2 * 619 - 1 = 1237))
  have h2 : (step^[2]) 619 = 2473 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1237) (by norm_num : 2 * 1237 - 1 = 2473))
  have h3 : (step^[3]) 619 = 4945 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 2473) (by norm_num : 2 * 2473 - 1 = 4945))
  have h4 : (step^[4]) 619 = 989 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 4945) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 4945) (by norm_num : 4945 / 5 = 989))
  have h5 : (step^[5]) 619 = 43 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num : Nat.Prime 23) (by norm_num : 23 ∣ 989) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 23 < 989) (by norm_num : 989 / 23 = 43))
  have h6 : (step^[6]) 619 = 85 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h7 : (step^[7]) 619 = 17 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 85) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 85) (by norm_num : 85 / 5 = 17))
  have h8 : (step^[8]) 619 = 33 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h9 : (step^[9]) 619 = 11 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h10 : (step^[10]) 619 = 21 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h11 : (step^[11]) 619 = 7 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h12 : (step^[12]) 619 = 13 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h13 : (step^[13]) 619 = 25 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h14 : (step^[14]) 619 = 5 := iter_succ_eq h13 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h15 : (step^[15]) 619 = 9 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h16 : (step^[16]) 619 = 3 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨16, Or.inl h16⟩

private theorem orbit_829 : ∃ k : ℕ, (step^[k]) 829 = 3 ∨ (step^[k]) 829 = 19 := by
  have h0 : (step^[0]) 829 = 829 := rfl
  have h1 : (step^[1]) 829 = 1657 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 829) (by norm_num : 2 * 829 - 1 = 1657))
  have h2 : (step^[2]) 829 = 3313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1657) (by norm_num : 2 * 1657 - 1 = 3313))
  have h3 : (step^[3]) 829 = 6625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 3313) (by norm_num : 2 * 3313 - 1 = 6625))
  have h4 : (step^[4]) 829 = 1325 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 6625) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 6625) (by norm_num : 6625 / 5 = 1325))
  have h5 : (step^[5]) 829 = 265 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 1325) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 1325) (by norm_num : 1325 / 5 = 265))
  have h6 : (step^[6]) 829 = 53 := iter_succ_eq h5 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 265) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 265) (by norm_num : 265 / 5 = 53))
  have h7 : (step^[7]) 829 = 105 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 53) (by norm_num : 2 * 53 - 1 = 105))
  have h8 : (step^[8]) 829 = 35 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 105) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 105) (by norm_num : 105 / 3 = 35))
  have h9 : (step^[9]) 829 = 7 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 35) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 35) (by norm_num : 35 / 5 = 7))
  have h10 : (step^[10]) 829 = 13 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h11 : (step^[11]) 829 = 25 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h12 : (step^[12]) 829 = 5 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h13 : (step^[13]) 829 = 9 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h14 : (step^[14]) 829 = 3 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨14, Or.inl h14⟩

private theorem orbit_1069 : ∃ k : ℕ, (step^[k]) 1069 = 3 ∨ (step^[k]) 1069 = 19 := by
  have h0 : (step^[0]) 1069 = 1069 := rfl
  have h1 : (step^[1]) 1069 = 2137 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1069) (by norm_num : 2 * 1069 - 1 = 2137))
  have h2 : (step^[2]) 1069 = 4273 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2137) (by norm_num : 2 * 2137 - 1 = 4273))
  have h3 : (step^[3]) 1069 = 8545 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 4273) (by norm_num : 2 * 4273 - 1 = 8545))
  have h4 : (step^[4]) 1069 = 1709 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 8545) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 8545) (by norm_num : 8545 / 5 = 1709))
  have h5 : (step^[5]) 1069 = 3417 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 1709) (by norm_num : 2 * 1709 - 1 = 3417))
  have h6 : (step^[6]) 1069 = 1139 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 3417) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 3417) (by norm_num : 3417 / 3 = 1139))
  have h7 : (step^[7]) 1069 = 67 := iter_succ_eq h6 (step_of_comp (d := 17) (by norm_num : Nat.Prime 17) (by norm_num : 17 ∣ 1139) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 17 < 1139) (by norm_num : 1139 / 17 = 67))
  have h8 : (step^[8]) 1069 = 133 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 67) (by norm_num : 2 * 67 - 1 = 133))
  have h9 : (step^[9]) 1069 = 19 := iter_succ_eq h8 (step_of_comp (d := 7) (by norm_num : Nat.Prime 7) (by norm_num : 7 ∣ 133) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 7 < 133) (by norm_num : 133 / 7 = 19))
  exact ⟨9, Or.inr h9⟩

private theorem orbit_1279 : ∃ k : ℕ, (step^[k]) 1279 = 3 ∨ (step^[k]) 1279 = 19 := by
  have h0 : (step^[0]) 1279 = 1279 := rfl
  have h1 : (step^[1]) 1279 = 2557 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1279) (by norm_num : 2 * 1279 - 1 = 2557))
  have h2 : (step^[2]) 1279 = 5113 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2557) (by norm_num : 2 * 2557 - 1 = 5113))
  have h3 : (step^[3]) 1279 = 10225 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 5113) (by norm_num : 2 * 5113 - 1 = 10225))
  have h4 : (step^[4]) 1279 = 2045 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 10225) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 10225) (by norm_num : 10225 / 5 = 2045))
  have h5 : (step^[5]) 1279 = 409 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 2045) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 2045) (by norm_num : 2045 / 5 = 409))
  have h6 : (step^[6]) 1279 = 817 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 409) (by norm_num : 2 * 409 - 1 = 817))
  have h7 : (step^[7]) 1279 = 43 := iter_succ_eq h6 (step_of_comp (d := 19) (by norm_num : Nat.Prime 19) (by norm_num : 19 ∣ 817) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 19 < 817) (by norm_num : 817 / 19 = 43))
  have h8 : (step^[8]) 1279 = 85 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h9 : (step^[9]) 1279 = 17 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 85) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 85) (by norm_num : 85 / 5 = 17))
  have h10 : (step^[10]) 1279 = 33 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h11 : (step^[11]) 1279 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h12 : (step^[12]) 1279 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : (step^[13]) 1279 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h14 : (step^[14]) 1279 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : (step^[15]) 1279 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : (step^[16]) 1279 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h17 : (step^[17]) 1279 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : (step^[18]) 1279 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem orbit_2089 : ∃ k : ℕ, (step^[k]) 2089 = 3 ∨ (step^[k]) 2089 = 19 := by
  have h0 : (step^[0]) 2089 = 2089 := rfl
  have h1 : (step^[1]) 2089 = 4177 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2089) (by norm_num : 2 * 2089 - 1 = 4177))
  have h2 : (step^[2]) 2089 = 8353 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4177) (by norm_num : 2 * 4177 - 1 = 8353))
  have h3 : (step^[3]) 2089 = 16705 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8353) (by norm_num : 2 * 8353 - 1 = 16705))
  have h4 : (step^[4]) 2089 = 3341 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 16705) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 16705) (by norm_num : 16705 / 5 = 3341))
  have h5 : (step^[5]) 2089 = 257 := iter_succ_eq h4 (step_of_comp (d := 13) (by norm_num : Nat.Prime 13) (by norm_num : 13 ∣ 3341) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 13 < 3341) (by norm_num : 3341 / 13 = 257))
  have h6 : (step^[6]) 2089 = 513 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 257) (by norm_num : 2 * 257 - 1 = 513))
  have h7 : (step^[7]) 2089 = 171 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 513) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 513) (by norm_num : 513 / 3 = 171))
  have h8 : (step^[8]) 2089 = 57 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 171) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 171) (by norm_num : 171 / 3 = 57))
  have h9 : (step^[9]) 2089 = 19 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 57) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 57) (by norm_num : 57 / 3 = 19))
  exact ⟨9, Or.inr h9⟩

private theorem orbit_2179 : ∃ k : ℕ, (step^[k]) 2179 = 3 ∨ (step^[k]) 2179 = 19 := by
  have h0 : (step^[0]) 2179 = 2179 := rfl
  have h1 : (step^[1]) 2179 = 4357 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2179) (by norm_num : 2 * 2179 - 1 = 4357))
  have h2 : (step^[2]) 2179 = 8713 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4357) (by norm_num : 2 * 4357 - 1 = 8713))
  have h3 : (step^[3]) 2179 = 17425 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8713) (by norm_num : 2 * 8713 - 1 = 17425))
  have h4 : (step^[4]) 2179 = 3485 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 17425) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 17425) (by norm_num : 17425 / 5 = 3485))
  have h5 : (step^[5]) 2179 = 697 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 3485) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 3485) (by norm_num : 3485 / 5 = 697))
  have h6 : (step^[6]) 2179 = 41 := iter_succ_eq h5 (step_of_comp (d := 17) (by norm_num : Nat.Prime 17) (by norm_num : 17 ∣ 697) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 17 < 697) (by norm_num : 697 / 17 = 41))
  have h7 : (step^[7]) 2179 = 81 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 41) (by norm_num : 2 * 41 - 1 = 81))
  have h8 : (step^[8]) 2179 = 27 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 81) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 81) (by norm_num : 81 / 3 = 27))
  have h9 : (step^[9]) 2179 = 9 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 27) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 27) (by norm_num : 27 / 3 = 9))
  have h10 : (step^[10]) 2179 = 3 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨10, Or.inl h10⟩

private theorem orbit_3019 : ∃ k : ℕ, (step^[k]) 3019 = 3 ∨ (step^[k]) 3019 = 19 := by
  have h0 : (step^[0]) 3019 = 3019 := rfl
  have h1 : (step^[1]) 3019 = 6037 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3019) (by norm_num : 2 * 3019 - 1 = 6037))
  have h2 : (step^[2]) 3019 = 12073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6037) (by norm_num : 2 * 6037 - 1 = 12073))
  have h3 : (step^[3]) 3019 = 24145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12073) (by norm_num : 2 * 12073 - 1 = 24145))
  have h4 : (step^[4]) 3019 = 4829 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 24145) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 24145) (by norm_num : 24145 / 5 = 4829))
  have h5 : (step^[5]) 3019 = 439 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 4829) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 4829) (by norm_num : 4829 / 11 = 439))
  have h6 : (step^[6]) 3019 = 877 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h7 : (step^[7]) 3019 = 1753 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h8 : (step^[8]) 3019 = 3505 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h9 : (step^[9]) 3019 = 701 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 3505) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 3505) (by norm_num : 3505 / 5 = 701))
  have h10 : (step^[10]) 3019 = 1401 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h11 : (step^[11]) 3019 = 467 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1401) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1401) (by norm_num : 1401 / 3 = 467))
  have h12 : (step^[12]) 3019 = 933 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h13 : (step^[13]) 3019 = 311 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 933) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 933) (by norm_num : 933 / 3 = 311))
  have h14 : (step^[14]) 3019 = 621 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h15 : (step^[15]) 3019 = 207 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 621) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 621) (by norm_num : 621 / 3 = 207))
  have h16 : (step^[16]) 3019 = 69 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 207) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 207) (by norm_num : 207 / 3 = 69))
  have h17 : (step^[17]) 3019 = 23 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 69) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 69) (by norm_num : 69 / 3 = 23))
  have h18 : (step^[18]) 3019 = 45 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h19 : (step^[19]) 3019 = 15 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 45) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 45) (by norm_num : 45 / 3 = 15))
  have h20 : (step^[20]) 3019 = 5 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 15) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 15) (by norm_num : 15 / 3 = 5))
  have h21 : (step^[21]) 3019 = 9 := iter_succ_eq h20 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h22 : (step^[22]) 3019 = 3 := iter_succ_eq h21 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨22, Or.inl h22⟩

private theorem orbit_3109 : ∃ k : ℕ, (step^[k]) 3109 = 3 ∨ (step^[k]) 3109 = 19 := by
  have h0 : (step^[0]) 3109 = 3109 := rfl
  have h1 : (step^[1]) 3109 = 6217 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3109) (by norm_num : 2 * 3109 - 1 = 6217))
  have h2 : (step^[2]) 3109 = 12433 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6217) (by norm_num : 2 * 6217 - 1 = 12433))
  have h3 : (step^[3]) 3109 = 24865 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12433) (by norm_num : 2 * 12433 - 1 = 24865))
  have h4 : (step^[4]) 3109 = 4973 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 24865) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 24865) (by norm_num : 24865 / 5 = 4973))
  have h5 : (step^[5]) 3109 = 9945 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 4973) (by norm_num : 2 * 4973 - 1 = 9945))
  have h6 : (step^[6]) 3109 = 3315 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9945) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9945) (by norm_num : 9945 / 3 = 3315))
  have h7 : (step^[7]) 3109 = 1105 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 3315) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 3315) (by norm_num : 3315 / 3 = 1105))
  have h8 : (step^[8]) 3109 = 221 := iter_succ_eq h7 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 1105) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 1105) (by norm_num : 1105 / 5 = 221))
  have h9 : (step^[9]) 3109 = 17 := iter_succ_eq h8 (step_of_comp (d := 13) (by norm_num : Nat.Prime 13) (by norm_num : 13 ∣ 221) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 13 < 221) (by norm_num : 221 / 13 = 17))
  have h10 : (step^[10]) 3109 = 33 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h11 : (step^[11]) 3109 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 33) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 33) (by norm_num : 33 / 3 = 11))
  have h12 : (step^[12]) 3109 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : (step^[13]) 3109 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h14 : (step^[14]) 3109 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : (step^[15]) 3109 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : (step^[16]) 3109 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h17 : (step^[17]) 3109 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : (step^[18]) 3109 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem orbit_3769 : ∃ k : ℕ, (step^[k]) 3769 = 3 ∨ (step^[k]) 3769 = 19 := by
  have h0 : (step^[0]) 3769 = 3769 := rfl
  have h1 : (step^[1]) 3769 = 7537 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3769) (by norm_num : 2 * 3769 - 1 = 7537))
  have h2 : (step^[2]) 3769 = 15073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 7537) (by norm_num : 2 * 7537 - 1 = 15073))
  have h3 : (step^[3]) 3769 = 30145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 15073) (by norm_num : 2 * 15073 - 1 = 30145))
  have h4 : (step^[4]) 3769 = 6029 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 30145) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 30145) (by norm_num : 30145 / 5 = 6029))
  have h5 : (step^[5]) 3769 = 12057 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6029) (by norm_num : 2 * 6029 - 1 = 12057))
  have h6 : (step^[6]) 3769 = 4019 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 12057) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 12057) (by norm_num : 12057 / 3 = 4019))
  have h7 : (step^[7]) 3769 = 8037 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 4019) (by norm_num : 2 * 4019 - 1 = 8037))
  have h8 : (step^[8]) 3769 = 2679 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 8037) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 8037) (by norm_num : 8037 / 3 = 2679))
  have h9 : (step^[9]) 3769 = 893 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 2679) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 2679) (by norm_num : 2679 / 3 = 893))
  have h10 : (step^[10]) 3769 = 47 := iter_succ_eq h9 (step_of_comp (d := 19) (by norm_num : Nat.Prime 19) (by norm_num : 19 ∣ 893) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 19 < 893) (by norm_num : 893 / 19 = 47))
  have h11 : (step^[11]) 3769 = 93 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h12 : (step^[12]) 3769 = 31 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 93) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 93) (by norm_num : 93 / 3 = 31))
  have h13 : (step^[13]) 3769 = 61 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h14 : (step^[14]) 3769 = 121 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h15 : (step^[15]) 3769 = 11 := iter_succ_eq h14 (step_of_comp (d := 11) (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 121) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 11 < 121) (by norm_num : 121 / 11 = 11))
  have h16 : (step^[16]) 3769 = 21 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h17 : (step^[17]) 3769 = 7 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 21) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 21) (by norm_num : 21 / 3 = 7))
  have h18 : (step^[18]) 3769 = 13 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h19 : (step^[19]) 3769 = 25 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h20 : (step^[20]) 3769 = 5 := iter_succ_eq h19 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 25) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 25) (by norm_num : 25 / 5 = 5))
  have h21 : (step^[21]) 3769 = 9 := iter_succ_eq h20 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h22 : (step^[22]) 3769 = 3 := iter_succ_eq h21 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 9) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 9) (by norm_num : 9 / 3 = 3))
  exact ⟨22, Or.inl h22⟩

private theorem orbit_4159 : ∃ k : ℕ, (step^[k]) 4159 = 3 ∨ (step^[k]) 4159 = 19 := by
  have h0 : (step^[0]) 4159 = 4159 := rfl
  have h1 : (step^[1]) 4159 = 8317 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4159) (by norm_num : 2 * 4159 - 1 = 8317))
  have h2 : (step^[2]) 4159 = 16633 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8317) (by norm_num : 2 * 8317 - 1 = 16633))
  have h3 : (step^[3]) 4159 = 33265 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 16633) (by norm_num : 2 * 16633 - 1 = 33265))
  have h4 : (step^[4]) 4159 = 6653 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 33265) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 33265) (by norm_num : 33265 / 5 = 6653))
  have h5 : (step^[5]) 4159 = 13305 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6653) (by norm_num : 2 * 6653 - 1 = 13305))
  have h6 : (step^[6]) 4159 = 4435 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 13305) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 13305) (by norm_num : 13305 / 3 = 4435))
  have h7 : (step^[7]) 4159 = 887 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 4435) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 4435) (by norm_num : 4435 / 5 = 887))
  have h8 : (step^[8]) 4159 = 1773 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 887) (by norm_num : 2 * 887 - 1 = 1773))
  have h9 : (step^[9]) 4159 = 591 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 1773) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 1773) (by norm_num : 1773 / 3 = 591))
  have h10 : (step^[10]) 4159 = 197 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 591) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 591) (by norm_num : 591 / 3 = 197))
  have h11 : (step^[11]) 4159 = 393 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 197) (by norm_num : 2 * 197 - 1 = 393))
  have h12 : (step^[12]) 4159 = 131 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 393) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 393) (by norm_num : 393 / 3 = 131))
  have h13 : (step^[13]) 4159 = 261 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 131) (by norm_num : 2 * 131 - 1 = 261))
  have h14 : (step^[14]) 4159 = 87 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 261) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 261) (by norm_num : 261 / 3 = 87))
  have h15 : (step^[15]) 4159 = 29 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 87) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 87) (by norm_num : 87 / 3 = 29))
  have h16 : (step^[16]) 4159 = 57 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h17 : (step^[17]) 4159 = 19 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num : Nat.Prime 3) (by norm_num : 3 ∣ 57) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 3 < 57) (by norm_num : 57 / 3 = 19))
  exact ⟨17, Or.inr h17⟩

private theorem orbit_4639 : ∃ k : ℕ, (step^[k]) 4639 = 3 ∨ (step^[k]) 4639 = 19 := by
  have h0 : (step^[0]) 4639 = 4639 := rfl
  have h1 : (step^[1]) 4639 = 9277 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4639) (by norm_num : 2 * 4639 - 1 = 9277))
  have h2 : (step^[2]) 4639 = 18553 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9277) (by norm_num : 2 * 9277 - 1 = 18553))
  have h3 : (step^[3]) 4639 = 37105 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 18553) (by norm_num : 2 * 18553 - 1 = 37105))
  have h4 : (step^[4]) 4639 = 7421 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num : Nat.Prime 5) (by norm_num : 5 ∣ 37105) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 5 < 37105) (by norm_num : 37105 / 5 = 7421))
  have h5 : (step^[5]) 4639 = 181 := iter_succ_eq h4 (step_of_comp (d := 41) (by norm_num : Nat.Prime 41) (by norm_num : 41 ∣ 7421) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 41 < 7421) (by norm_num : 7421 / 41 = 181))
  have h6 : (step^[6]) 4639 = 361 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 181) (by norm_num : 2 * 181 - 1 = 361))
  have h7 : (step^[7]) 4639 = 19 := iter_succ_eq h6 (step_of_comp (d := 19) (by norm_num : Nat.Prime 19) (by norm_num : 19 ∣ 361) (fun q hq1 hq2 => by interval_cases q <;> norm_num) (by norm_num : 19 < 361) (by norm_num : 361 / 19 = 19))
  exact ⟨7, Or.inr h7⟩

private theorem block_1_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_331
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))

private theorem block_1_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_1531
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))

private theorem block_1_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_2131
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_2311
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))

private theorem block_1_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_2791
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_3061
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_3181
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))

private theorem block_1_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4231
  · exact orbit_4261
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))

private theorem block_1_150_166 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 166)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4621
  · exact absurd h2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 139) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4861
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4951
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))

private theorem all_rem_1 (q : ℕ) (hhi : q ≤ 166)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  rcases Nat.lt_or_ge q 30 with h30 | h30
  · exact block_1_0_29 q (Nat.zero_le q) (Nat.lt_succ_iff.mp h30) hp h2 h4
  rcases Nat.lt_or_ge q 60 with h60 | h60
  · exact block_1_30_59 q h30 (Nat.lt_succ_iff.mp h60) hp h2 h4
  rcases Nat.lt_or_ge q 90 with h90 | h90
  · exact block_1_60_89 q h60 (Nat.lt_succ_iff.mp h90) hp h2 h4
  rcases Nat.lt_or_ge q 120 with h120 | h120
  · exact block_1_90_119 q h90 (Nat.lt_succ_iff.mp h120) hp h2 h4
  rcases Nat.lt_or_ge q 150 with h150 | h150
  · exact block_1_120_149 q h120 (Nat.lt_succ_iff.mp h150) hp h2 h4
  exact block_1_150_166 q h150 hhi hp h2 h4

private theorem block_19_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact orbit_19
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_79
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_439
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_499
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_619
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_829
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))

private theorem block_19_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_1069
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_1279
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))

private theorem block_19_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_2089
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_2179
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))

private theorem block_19_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact absurd h4 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_3019
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_3109
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))

private theorem block_19_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_3769
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4159
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))

private theorem block_19_150_166 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 166)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact orbit_4639
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))

private theorem all_rem_19 (q : ℕ) (hhi : q ≤ 166)
    (hp : (30 * q + 19).Prime) (h2 : (2 * (30 * q + 19) - 1).Prime)
    (h4 : (4 * (30 * q + 19) - 3).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 19) = 3 ∨ (step^[k]) (30 * q + 19) = 19 := by
  rcases Nat.lt_or_ge q 30 with h30 | h30
  · exact block_19_0_29 q (Nat.zero_le q) (Nat.lt_succ_iff.mp h30) hp h2 h4
  rcases Nat.lt_or_ge q 60 with h60 | h60
  · exact block_19_30_59 q h30 (Nat.lt_succ_iff.mp h60) hp h2 h4
  rcases Nat.lt_or_ge q 90 with h90 | h90
  · exact block_19_60_89 q h60 (Nat.lt_succ_iff.mp h90) hp h2 h4
  rcases Nat.lt_or_ge q 120 with h120 | h120
  · exact block_19_90_119 q h90 (Nat.lt_succ_iff.mp h120) hp h2 h4
  rcases Nat.lt_or_ge q 150 with h150 | h150
  · exact block_19_120_149 q h120 (Nat.lt_succ_iff.mp h150) hp h2 h4
  exact block_19_150_166 q h150 hhi hp h2 h4

private lemma mod30_cases (p : ℕ) (hp : p.Prime) (h2 : (2 * p - 1).Prime) (h4 : (4 * p - 3).Prime)
    (hne2 : p ≠ 2) : p % 30 = 1 ∨ p % 30 = 19 := by
  have hpge2 := hp.two_le
  have h2a : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd rfl hne2
    · exact ho
  have hpne3 : p ≠ 3 := by rintro rfl; norm_num at h4
  have h3a : p % 3 = 1 := by
    have hnd : ¬ 3 ∣ p := by intro h; rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h | h
    · exact h
    · have hdvd : 3 ∣ 2 * p - 1 := by omega
      rcases h2.eq_one_or_self_of_dvd 3 hdvd with h1 | h1 <;> omega
  have hpne5 : p ≠ 5 := by rintro rfl; norm_num at h2
  have h5a : p % 5 = 1 ∨ p % 5 = 4 := by
    have hnd : ¬ 5 ∣ p := by intro h; rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h1 <;> omega
    have hmod : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases hmod with h | h | h | h
    · exact Or.inl h
    · have hdvd : 5 ∣ 4 * p - 3 := by omega
      rcases h4.eq_one_or_self_of_dvd 5 hdvd with h1 | h1 <;> omega
    · have hdvd : 5 ∣ 2 * p - 1 := by omega
      rcases h2.eq_one_or_self_of_dvd 5 hdvd with h1 | h1 <;> omega
    · exact Or.inr h
  omega

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 5000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
    ((¬ (8 * p - 7).Prime ∧ (8 * p - 7).minFac < 11) ∨
     ((8 * p - 7).Prime ∧ ¬ (16 * p - 15).Prime ∧ (16 * p - 15).minFac < 17) ∨
     ((8 * p - 7).Prime ∧ (16 * p - 15).Prime ∧ ¬ (32 * p - 31).Prime ∧
        (32 * p - 31).minFac < 33)) →
    ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19

def H2 : Prop :=
  ∀ p : ℕ, 5000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
    ((¬ (8 * p - 7).Prime ∧ (8 * p - 7).minFac < 11) ∨
     ((8 * p - 7).Prime ∧ ¬ (16 * p - 15).Prime ∧ (16 * p - 15).minFac < 17) ∨
     ((8 * p - 7).Prime ∧ (16 * p - 15).Prime ∧ ¬ (32 * p - 31).Prime ∧
        (32 * p - 31).minFac < 33)) →
    ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19

theorem H1_holds : H1 := by
  intro p hle hp h2 h4 _
  by_cases hpeq2 : p = 2
  · subst hpeq2; exact orbit_2
  · rcases mod30_cases p hp h2 h4 hpeq2 with hm | hm
    · have hq : p = 30 * (p / 30) + 1 := by omega
      have hqle : p / 30 ≤ 166 := by omega
      rw [hq] at hp h2 h4 ⊢
      exact all_rem_1 (p / 30) hqle hp h2 h4
    · have hq : p = 30 * (p / 30) + 19 := by omega
      have hqle : p / 30 ≤ 166 := by omega
      rw [hq] at hp h2 h4 ⊢
      exact all_rem_19 (p / 30) hqle hp h2 h4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R2.H2 := by
  intro h1 h2 p hp hp2 hp4 hc
  rcases Nat.lt_or_ge 5000 p with h | h
  · exact h2 p h hp hp2 hp4 hc
  · exact h1 p h hp hp2 hp4 hc

end OMA.R_oeis_a087717_R2_H2_R1
