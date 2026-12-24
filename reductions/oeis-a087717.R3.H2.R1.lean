import OMAReductions.R_oeis_a087717_R3
import Mathlib

/-! Threshold split for H2 of oeis-a087717.R3 at p = 5000 (mod 60 filter: p % 60 ∈ [19, 31]). -/

namespace OMA.R_oeis_a087717_R3_H2_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R3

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

private theorem drop_79 : ∃ j : ℕ, (step^[j]) 79 < 79 := by
  have h0 : step^[0] 79 = 79 := rfl
  have h1 : step^[1] 79 = 157 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 79) (by norm_num : 2 * 79 - 1 = 157))
  have h2 : step^[2] 79 = 313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 157) (by norm_num : 2 * 157 - 1 = 313))
  have h3 : step^[3] 79 = 625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 313) (by norm_num : 2 * 313 - 1 = 625))
  have h4 : step^[4] 79 = 125 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 625 / 5 = 125))
  have h5 : step^[5] 79 = 25 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 125 / 5 = 25))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_439 : ∃ j : ℕ, (step^[j]) 439 < 439 := by
  have h0 : step^[0] 439 = 439 := rfl
  have h1 : step^[1] 439 = 877 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h2 : step^[2] 439 = 1753 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h3 : step^[3] 439 = 3505 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h4 : step^[4] 439 = 701 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3505 / 5 = 701))
  have h5 : step^[5] 439 = 1401 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h6 : step^[6] 439 = 467 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1401 / 3 = 467))
  have h7 : step^[7] 439 = 933 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h8 : step^[8] 439 = 311 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 933 / 3 = 311))
  exact ⟨8, by rw [h8]; norm_num⟩

private theorem drop_499 : ∃ j : ℕ, (step^[j]) 499 < 499 := by
  have h0 : step^[0] 499 = 499 := rfl
  have h1 : step^[1] 499 = 997 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 499) (by norm_num : 2 * 499 - 1 = 997))
  have h2 : step^[2] 499 = 1993 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 997) (by norm_num : 2 * 997 - 1 = 1993))
  have h3 : step^[3] 499 = 3985 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1993) (by norm_num : 2 * 1993 - 1 = 3985))
  have h4 : step^[4] 499 = 797 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3985 / 5 = 797))
  have h5 : step^[5] 499 = 1593 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 797) (by norm_num : 2 * 797 - 1 = 1593))
  have h6 : step^[6] 499 = 531 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1593 / 3 = 531))
  have h7 : step^[7] 499 = 177 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 531 / 3 = 177))
  exact ⟨7, by rw [h7]; norm_num⟩

private theorem drop_619 : ∃ j : ℕ, (step^[j]) 619 < 619 := by
  have h0 : step^[0] 619 = 619 := rfl
  have h1 : step^[1] 619 = 1237 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 619) (by norm_num : 2 * 619 - 1 = 1237))
  have h2 : step^[2] 619 = 2473 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1237) (by norm_num : 2 * 1237 - 1 = 2473))
  have h3 : step^[3] 619 = 4945 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 2473) (by norm_num : 2 * 2473 - 1 = 4945))
  have h4 : step^[4] 619 = 989 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4945 / 5 = 989))
  have h5 : step^[5] 619 = 43 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 989 / 23 = 43))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_1279 : ∃ j : ℕ, (step^[j]) 1279 < 1279 := by
  have h0 : step^[0] 1279 = 1279 := rfl
  have h1 : step^[1] 1279 = 2557 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1279) (by norm_num : 2 * 1279 - 1 = 2557))
  have h2 : step^[2] 1279 = 5113 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2557) (by norm_num : 2 * 2557 - 1 = 5113))
  have h3 : step^[3] 1279 = 10225 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 5113) (by norm_num : 2 * 5113 - 1 = 10225))
  have h4 : step^[4] 1279 = 2045 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 10225 / 5 = 2045))
  have h5 : step^[5] 1279 = 409 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 2045 / 5 = 409))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_2179 : ∃ j : ℕ, (step^[j]) 2179 < 2179 := by
  have h0 : step^[0] 2179 = 2179 := rfl
  have h1 : step^[1] 2179 = 4357 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2179) (by norm_num : 2 * 2179 - 1 = 4357))
  have h2 : step^[2] 2179 = 8713 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4357) (by norm_num : 2 * 4357 - 1 = 8713))
  have h3 : step^[3] 2179 = 17425 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8713) (by norm_num : 2 * 8713 - 1 = 17425))
  have h4 : step^[4] 2179 = 3485 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 17425 / 5 = 3485))
  have h5 : step^[5] 2179 = 697 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3485 / 5 = 697))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_3019 : ∃ j : ℕ, (step^[j]) 3019 < 3019 := by
  have h0 : step^[0] 3019 = 3019 := rfl
  have h1 : step^[1] 3019 = 6037 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3019) (by norm_num : 2 * 3019 - 1 = 6037))
  have h2 : step^[2] 3019 = 12073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6037) (by norm_num : 2 * 6037 - 1 = 12073))
  have h3 : step^[3] 3019 = 24145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12073) (by norm_num : 2 * 12073 - 1 = 24145))
  have h4 : step^[4] 3019 = 4829 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 24145 / 5 = 4829))
  have h5 : step^[5] 3019 = 439 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4829 / 11 = 439))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_4159 : ∃ j : ℕ, (step^[j]) 4159 < 4159 := by
  have h0 : step^[0] 4159 = 4159 := rfl
  have h1 : step^[1] 4159 = 8317 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4159) (by norm_num : 2 * 4159 - 1 = 8317))
  have h2 : step^[2] 4159 = 16633 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8317) (by norm_num : 2 * 8317 - 1 = 16633))
  have h3 : step^[3] 4159 = 33265 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 16633) (by norm_num : 2 * 16633 - 1 = 33265))
  have h4 : step^[4] 4159 = 6653 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 33265 / 5 = 6653))
  have h5 : step^[5] 4159 = 13305 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6653) (by norm_num : 2 * 6653 - 1 = 13305))
  have h6 : step^[6] 4159 = 4435 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 13305 / 3 = 4435))
  have h7 : step^[7] 4159 = 887 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4435 / 5 = 887))
  exact ⟨7, by rw [h7]; norm_num⟩

private theorem drop_4639 : ∃ j : ℕ, (step^[j]) 4639 < 4639 := by
  have h0 : step^[0] 4639 = 4639 := rfl
  have h1 : step^[1] 4639 = 9277 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4639) (by norm_num : 2 * 4639 - 1 = 9277))
  have h2 : step^[2] 4639 = 18553 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9277) (by norm_num : 2 * 9277 - 1 = 18553))
  have h3 : step^[3] 4639 = 37105 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 18553) (by norm_num : 2 * 18553 - 1 = 37105))
  have h4 : step^[4] 4639 = 7421 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 37105 / 5 = 7421))
  have h5 : step^[5] 4639 = 181 := iter_succ_eq h4 (step_of_comp (d := 41) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 7421 / 41 = 181))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_331 : ∃ j : ℕ, (step^[j]) 331 < 331 := by
  have h0 : step^[0] 331 = 331 := rfl
  have h1 : step^[1] 331 = 661 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 331) (by norm_num : 2 * 331 - 1 = 661))
  have h2 : step^[2] 331 = 1321 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 661) (by norm_num : 2 * 661 - 1 = 1321))
  have h3 : step^[3] 331 = 2641 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1321) (by norm_num : 2 * 1321 - 1 = 2641))
  have h4 : step^[4] 331 = 139 := iter_succ_eq h3 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 2641 / 19 = 139))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_1531 : ∃ j : ℕ, (step^[j]) 1531 < 1531 := by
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
  exact ⟨9, by rw [h9]; norm_num⟩

private theorem drop_2131 : ∃ j : ℕ, (step^[j]) 2131 < 2131 := by
  have h0 : step^[0] 2131 = 2131 := rfl
  have h1 : step^[1] 2131 = 4261 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2131) (by norm_num : 2 * 2131 - 1 = 4261))
  have h2 : step^[2] 2131 = 8521 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4261) (by norm_num : 2 * 4261 - 1 = 8521))
  have h3 : step^[3] 2131 = 17041 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8521) (by norm_num : 2 * 8521 - 1 = 17041))
  have h4 : step^[4] 2131 = 34081 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 17041) (by norm_num : 2 * 17041 - 1 = 34081))
  have h5 : step^[5] 2131 = 197 := iter_succ_eq h4 (step_of_comp (d := 173) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 90 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 120 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 150 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 34081 / 173 = 197))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_2311 : ∃ j : ℕ, (step^[j]) 2311 < 2311 := by
  have h0 : step^[0] 2311 = 2311 := rfl
  have h1 : step^[1] 2311 = 4621 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2311) (by norm_num : 2 * 2311 - 1 = 4621))
  have h2 : step^[2] 2311 = 9241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4621) (by norm_num : 2 * 4621 - 1 = 9241))
  have h3 : step^[3] 2311 = 18481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 9241) (by norm_num : 2 * 9241 - 1 = 18481))
  have h4 : step^[4] 2311 = 36961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 18481) (by norm_num : 2 * 18481 - 1 = 36961))
  have h5 : step^[5] 2311 = 1607 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 36961 / 23 = 1607))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_2791 : ∃ j : ℕ, (step^[j]) 2791 < 2791 := by
  have h0 : step^[0] 2791 = 2791 := rfl
  have h1 : step^[1] 2791 = 5581 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2791) (by norm_num : 2 * 2791 - 1 = 5581))
  have h2 : step^[2] 2791 = 11161 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 5581) (by norm_num : 2 * 5581 - 1 = 11161))
  have h3 : step^[3] 2791 = 22321 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 11161) (by norm_num : 2 * 11161 - 1 = 22321))
  have h4 : step^[4] 2791 = 1717 := iter_succ_eq h3 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 22321 / 13 = 1717))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_4231 : ∃ j : ℕ, (step^[j]) 4231 < 4231 := by
  have h0 : step^[0] 4231 = 4231 := rfl
  have h1 : step^[1] 4231 = 8461 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4231) (by norm_num : 2 * 4231 - 1 = 8461))
  have h2 : step^[2] 4231 = 16921 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8461) (by norm_num : 2 * 8461 - 1 = 16921))
  have h3 : step^[3] 4231 = 33841 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 16921) (by norm_num : 2 * 16921 - 1 = 33841))
  have h4 : step^[4] 4231 = 787 := iter_succ_eq h3 (step_of_comp (d := 43) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 33841 / 43 = 787))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_4951 : ∃ j : ℕ, (step^[j]) 4951 < 4951 := by
  have h0 : step^[0] 4951 = 4951 := rfl
  have h1 : step^[1] 4951 = 9901 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4951) (by norm_num : 2 * 4951 - 1 = 9901))
  have h2 : step^[2] 4951 = 19801 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9901) (by norm_num : 2 * 9901 - 1 = 19801))
  have h3 : step^[3] 4951 = 39601 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 19801) (by norm_num : 2 * 19801 - 1 = 39601))
  have h4 : step^[4] 4951 = 199 := iter_succ_eq h3 (step_of_comp (d := 199) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 90 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 120 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 150 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 180 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 39601 / 199 = 199))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem block_19_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (hgt : 19 < 60 * q + 19) :
    ∃ j : ℕ, (step^[j]) (60 * q + 19) < 60 * q + 19 := by
  interval_cases q
  · omega
  · exact drop_79
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_439
  · exact drop_499
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_619
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_1279
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
private theorem block_19_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (hgt : 19 < 60 * q + 19) :
    ∃ j : ℕ, (step^[j]) (60 * q + 19) < 60 * q + 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_2179
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_3019
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
private theorem block_19_60_83 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 83)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (hgt : 19 < 60 * q + 19) :
    ∃ j : ℕ, (step^[j]) (60 * q + 19) < 60 * q + 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_4159
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_4639
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
private theorem drop_mod_19 (p : ℕ) (hle : p ≤ 5000) (hgt : 19 < p) (hm : p % 60 = 19)
    (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime) :
    ∃ j : ℕ, (step^[j]) p < p := by
  have hpq : p = 60 * (p / 60) + 19 := by omega
  rw [hpq] at hp hp2 hp4 hgt ⊢
  set q := p / 60
  have hq : q ≤ 83 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_19_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_19_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  exact block_19_60_83 q (by omega) hq hp hp2 hp4 hgt

private theorem block_31_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (hgt : 19 < 60 * q + 31) :
    ∃ j : ℕ, (step^[j]) (60 * q + 31) < 60 * q + 31 := by
  interval_cases q
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_331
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
  · exact drop_1531
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_31_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (hgt : 19 < 60 * q + 31) :
    ∃ j : ℕ, (step^[j]) (60 * q + 31) < 60 * q + 31 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_2131
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_2311
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_2791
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
private theorem block_31_60_82 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 82)
    (hp : (60 * q + 31).Prime) (hp2 : (2 * (60 * q + 31) - 1).Prime)
    (hp4 : (4 * (60 * q + 31) - 3).Prime) (hgt : 19 < 60 * q + 31) :
    ∃ j : ℕ, (step^[j]) (60 * q + 31) < 60 * q + 31 := by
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
  · exact drop_4231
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
  · exact drop_4951
private theorem drop_mod_31 (p : ℕ) (hle : p ≤ 5000) (hgt : 19 < p) (hm : p % 60 = 31)
    (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime) :
    ∃ j : ℕ, (step^[j]) p < p := by
  have hpq : p = 60 * (p / 60) + 31 := by omega
  rw [hpq] at hp hp2 hp4 hgt ⊢
  set q := p / 60
  have hq : q ≤ 82 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_31_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_31_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  exact block_31_60_82 q (by omega) hq hp hp2 hp4 hgt

private lemma mod60_cases (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h4 : p % 4 = 3) (hgt : 19 < p) : p % 60 = 19 ∨ p % 60 = 31 := by
  have h3a : p % 3 ≠ 0 := fun h => by rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h3b : (2 * p - 1) % 3 ≠ 0 := fun h => by rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp3 : p % 3 = 1 := by
    have hlt : p % 3 < 3 := by omega
    interval_cases h : p % 3 <;> omega
  have h5a : p % 5 ≠ 0 := fun h => by rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5b : (2 * p - 1) % 5 ≠ 0 := fun h => by rcases hp2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5c : (4 * p - 3) % 5 ≠ 0 := fun h => by rcases hp4.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by
    have hlt : p % 5 < 5 := by omega
    interval_cases h : p % 5 <;> omega
  omega

def H1 : Prop := ∀ p : ℕ, p ≤ 5000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 → 19 < p → ∃ j : ℕ, (step^[j]) p < p
def H2 : Prop := ∀ p : ℕ, 5000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 → 19 < p → ∃ j : ℕ, (step^[j]) p < p

theorem H1_holds : H1 := by
  intro p hle hp hp2 hp4 h4 hgt
  rcases mod60_cases p hp hp2 hp4 h4 hgt with hm | hm
  · exact drop_mod_19 p hle hgt hm hp hp2 hp4
  · exact drop_mod_31 p hle hgt hm hp hp2 hp4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R3.H2 := by
  intro h1 h2 p hp hp2 hp4 h4 hgt
  rcases Nat.lt_or_ge 5000 p with h | h
  · exact h2 p h hp hp2 hp4 h4 hgt
  · exact h1 p h hp hp2 hp4 h4 hgt

end OMA.R_oeis_a087717_R3_H2_R1
