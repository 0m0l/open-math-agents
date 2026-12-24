import OMAReductions.R_oeis_a087717_R4
import Mathlib

/-! Threshold split for H4 of oeis-a087717.R4 at p = 10000 (mod 60 filter: p ≡ 19 mod 60). -/

namespace OMA.R_oeis_a087717_R4_H4_R1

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

private theorem reach_19 : ∃ k : ℕ, step^[k] 19 = 3 ∨ step^[k] 19 = 19 := by
  have h0 : step^[0] 19 = 19 := rfl
  exact ⟨0, Or.inr h0⟩

private theorem reach_79 : ∃ k : ℕ, step^[k] 79 = 3 ∨ step^[k] 79 = 19 := by
  have h0 : step^[0] 79 = 79 := rfl
  have h1 : step^[1] 79 = 157 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 79) (by norm_num : 2 * 79 - 1 = 157))
  have h2 : step^[2] 79 = 313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 157) (by norm_num : 2 * 157 - 1 = 313))
  have h3 : step^[3] 79 = 625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 313) (by norm_num : 2 * 313 - 1 = 625))
  have h4 : step^[4] 79 = 125 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 625 / 5 = 125))
  have h5 : step^[5] 79 = 25 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 125 / 5 = 25))
  have h6 : step^[6] 79 = 5 := iter_succ_eq h5 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h7 : step^[7] 79 = 9 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h8 : step^[8] 79 = 3 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨8, Or.inl h8⟩

private theorem reach_439 : ∃ k : ℕ, step^[k] 439 = 3 ∨ step^[k] 439 = 19 := by
  have h0 : step^[0] 439 = 439 := rfl
  have h1 : step^[1] 439 = 877 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h2 : step^[2] 439 = 1753 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h3 : step^[3] 439 = 3505 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h4 : step^[4] 439 = 701 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3505 / 5 = 701))
  have h5 : step^[5] 439 = 1401 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h6 : step^[6] 439 = 467 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1401 / 3 = 467))
  have h7 : step^[7] 439 = 933 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h8 : step^[8] 439 = 311 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 933 / 3 = 311))
  have h9 : step^[9] 439 = 621 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h10 : step^[10] 439 = 207 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 621 / 3 = 207))
  have h11 : step^[11] 439 = 69 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 207 / 3 = 69))
  have h12 : step^[12] 439 = 23 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 69 / 3 = 23))
  have h13 : step^[13] 439 = 45 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h14 : step^[14] 439 = 15 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 45 / 3 = 15))
  have h15 : step^[15] 439 = 5 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 15 / 3 = 5))
  have h16 : step^[16] 439 = 9 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h17 : step^[17] 439 = 3 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨17, Or.inl h17⟩

private theorem reach_499 : ∃ k : ℕ, step^[k] 499 = 3 ∨ step^[k] 499 = 19 := by
  have h0 : step^[0] 499 = 499 := rfl
  have h1 : step^[1] 499 = 997 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 499) (by norm_num : 2 * 499 - 1 = 997))
  have h2 : step^[2] 499 = 1993 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 997) (by norm_num : 2 * 997 - 1 = 1993))
  have h3 : step^[3] 499 = 3985 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 1993) (by norm_num : 2 * 1993 - 1 = 3985))
  have h4 : step^[4] 499 = 797 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3985 / 5 = 797))
  have h5 : step^[5] 499 = 1593 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 797) (by norm_num : 2 * 797 - 1 = 1593))
  have h6 : step^[6] 499 = 531 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1593 / 3 = 531))
  have h7 : step^[7] 499 = 177 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 531 / 3 = 177))
  have h8 : step^[8] 499 = 59 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 177 / 3 = 59))
  have h9 : step^[9] 499 = 117 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 59) (by norm_num : 2 * 59 - 1 = 117))
  have h10 : step^[10] 499 = 39 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 117 / 3 = 39))
  have h11 : step^[11] 499 = 13 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 39 / 3 = 13))
  have h12 : step^[12] 499 = 25 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h13 : step^[13] 499 = 5 := iter_succ_eq h12 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h14 : step^[14] 499 = 9 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h15 : step^[15] 499 = 3 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨15, Or.inl h15⟩

private theorem reach_619 : ∃ k : ℕ, step^[k] 619 = 3 ∨ step^[k] 619 = 19 := by
  have h0 : step^[0] 619 = 619 := rfl
  have h1 : step^[1] 619 = 1237 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 619) (by norm_num : 2 * 619 - 1 = 1237))
  have h2 : step^[2] 619 = 2473 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1237) (by norm_num : 2 * 1237 - 1 = 2473))
  have h3 : step^[3] 619 = 4945 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 2473) (by norm_num : 2 * 2473 - 1 = 4945))
  have h4 : step^[4] 619 = 989 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4945 / 5 = 989))
  have h5 : step^[5] 619 = 43 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 989 / 23 = 43))
  have h6 : step^[6] 619 = 85 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h7 : step^[7] 619 = 17 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 85 / 5 = 17))
  have h8 : step^[8] 619 = 33 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h9 : step^[9] 619 = 11 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h10 : step^[10] 619 = 21 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h11 : step^[11] 619 = 7 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h12 : step^[12] 619 = 13 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h13 : step^[13] 619 = 25 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h14 : step^[14] 619 = 5 := iter_succ_eq h13 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h15 : step^[15] 619 = 9 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h16 : step^[16] 619 = 3 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨16, Or.inl h16⟩

private theorem reach_1279 : ∃ k : ℕ, step^[k] 1279 = 3 ∨ step^[k] 1279 = 19 := by
  have h0 : step^[0] 1279 = 1279 := rfl
  have h1 : step^[1] 1279 = 2557 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1279) (by norm_num : 2 * 1279 - 1 = 2557))
  have h2 : step^[2] 1279 = 5113 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2557) (by norm_num : 2 * 2557 - 1 = 5113))
  have h3 : step^[3] 1279 = 10225 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 5113) (by norm_num : 2 * 5113 - 1 = 10225))
  have h4 : step^[4] 1279 = 2045 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 10225 / 5 = 2045))
  have h5 : step^[5] 1279 = 409 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 2045 / 5 = 409))
  have h6 : step^[6] 1279 = 817 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 409) (by norm_num : 2 * 409 - 1 = 817))
  have h7 : step^[7] 1279 = 43 := iter_succ_eq h6 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 817 / 19 = 43))
  have h8 : step^[8] 1279 = 85 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h9 : step^[9] 1279 = 17 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 85 / 5 = 17))
  have h10 : step^[10] 1279 = 33 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h11 : step^[11] 1279 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h12 : step^[12] 1279 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : step^[13] 1279 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h14 : step^[14] 1279 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : step^[15] 1279 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : step^[16] 1279 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 1279 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 1279 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem reach_2179 : ∃ k : ℕ, step^[k] 2179 = 3 ∨ step^[k] 2179 = 19 := by
  have h0 : step^[0] 2179 = 2179 := rfl
  have h1 : step^[1] 2179 = 4357 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2179) (by norm_num : 2 * 2179 - 1 = 4357))
  have h2 : step^[2] 2179 = 8713 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4357) (by norm_num : 2 * 4357 - 1 = 8713))
  have h3 : step^[3] 2179 = 17425 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8713) (by norm_num : 2 * 8713 - 1 = 17425))
  have h4 : step^[4] 2179 = 3485 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 17425 / 5 = 3485))
  have h5 : step^[5] 2179 = 697 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3485 / 5 = 697))
  have h6 : step^[6] 2179 = 41 := iter_succ_eq h5 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 697 / 17 = 41))
  have h7 : step^[7] 2179 = 81 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 41) (by norm_num : 2 * 41 - 1 = 81))
  have h8 : step^[8] 2179 = 27 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 81 / 3 = 27))
  have h9 : step^[9] 2179 = 9 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 27 / 3 = 9))
  have h10 : step^[10] 2179 = 3 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨10, Or.inl h10⟩

private theorem reach_3019 : ∃ k : ℕ, step^[k] 3019 = 3 ∨ step^[k] 3019 = 19 := by
  have h0 : step^[0] 3019 = 3019 := rfl
  have h1 : step^[1] 3019 = 6037 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3019) (by norm_num : 2 * 3019 - 1 = 6037))
  have h2 : step^[2] 3019 = 12073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6037) (by norm_num : 2 * 6037 - 1 = 12073))
  have h3 : step^[3] 3019 = 24145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12073) (by norm_num : 2 * 12073 - 1 = 24145))
  have h4 : step^[4] 3019 = 4829 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 24145 / 5 = 4829))
  have h5 : step^[5] 3019 = 439 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4829 / 11 = 439))
  have h6 : step^[6] 3019 = 877 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 439) (by norm_num : 2 * 439 - 1 = 877))
  have h7 : step^[7] 3019 = 1753 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h8 : step^[8] 3019 = 3505 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h9 : step^[9] 3019 = 701 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3505 / 5 = 701))
  have h10 : step^[10] 3019 = 1401 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h11 : step^[11] 3019 = 467 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1401 / 3 = 467))
  have h12 : step^[12] 3019 = 933 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h13 : step^[13] 3019 = 311 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 933 / 3 = 311))
  have h14 : step^[14] 3019 = 621 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h15 : step^[15] 3019 = 207 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 621 / 3 = 207))
  have h16 : step^[16] 3019 = 69 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 207 / 3 = 69))
  have h17 : step^[17] 3019 = 23 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 69 / 3 = 23))
  have h18 : step^[18] 3019 = 45 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h19 : step^[19] 3019 = 15 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 45 / 3 = 15))
  have h20 : step^[20] 3019 = 5 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 15 / 3 = 5))
  have h21 : step^[21] 3019 = 9 := iter_succ_eq h20 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h22 : step^[22] 3019 = 3 := iter_succ_eq h21 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨22, Or.inl h22⟩

private theorem reach_4159 : ∃ k : ℕ, step^[k] 4159 = 3 ∨ step^[k] 4159 = 19 := by
  have h0 : step^[0] 4159 = 4159 := rfl
  have h1 : step^[1] 4159 = 8317 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4159) (by norm_num : 2 * 4159 - 1 = 8317))
  have h2 : step^[2] 4159 = 16633 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8317) (by norm_num : 2 * 8317 - 1 = 16633))
  have h3 : step^[3] 4159 = 33265 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 16633) (by norm_num : 2 * 16633 - 1 = 33265))
  have h4 : step^[4] 4159 = 6653 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 33265 / 5 = 6653))
  have h5 : step^[5] 4159 = 13305 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6653) (by norm_num : 2 * 6653 - 1 = 13305))
  have h6 : step^[6] 4159 = 4435 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 13305 / 3 = 4435))
  have h7 : step^[7] 4159 = 887 := iter_succ_eq h6 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 4435 / 5 = 887))
  have h8 : step^[8] 4159 = 1773 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 887) (by norm_num : 2 * 887 - 1 = 1773))
  have h9 : step^[9] 4159 = 591 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1773 / 3 = 591))
  have h10 : step^[10] 4159 = 197 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 591 / 3 = 197))
  have h11 : step^[11] 4159 = 393 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 197) (by norm_num : 2 * 197 - 1 = 393))
  have h12 : step^[12] 4159 = 131 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 393 / 3 = 131))
  have h13 : step^[13] 4159 = 261 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 131) (by norm_num : 2 * 131 - 1 = 261))
  have h14 : step^[14] 4159 = 87 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 261 / 3 = 87))
  have h15 : step^[15] 4159 = 29 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 87 / 3 = 29))
  have h16 : step^[16] 4159 = 57 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h17 : step^[17] 4159 = 19 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 57 / 3 = 19))
  exact ⟨17, Or.inr h17⟩

private theorem reach_4639 : ∃ k : ℕ, step^[k] 4639 = 3 ∨ step^[k] 4639 = 19 := by
  have h0 : step^[0] 4639 = 4639 := rfl
  have h1 : step^[1] 4639 = 9277 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4639) (by norm_num : 2 * 4639 - 1 = 9277))
  have h2 : step^[2] 4639 = 18553 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9277) (by norm_num : 2 * 9277 - 1 = 18553))
  have h3 : step^[3] 4639 = 37105 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 18553) (by norm_num : 2 * 18553 - 1 = 37105))
  have h4 : step^[4] 4639 = 7421 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 37105 / 5 = 7421))
  have h5 : step^[5] 4639 = 181 := iter_succ_eq h4 (step_of_comp (d := 41) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 7421 / 41 = 181))
  have h6 : step^[6] 4639 = 361 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 181) (by norm_num : 2 * 181 - 1 = 361))
  have h7 : step^[7] 4639 = 19 := iter_succ_eq h6 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 361 / 19 = 19))
  exact ⟨7, Or.inr h7⟩

private theorem reach_5419 : ∃ k : ℕ, step^[k] 5419 = 3 ∨ step^[k] 5419 = 19 := by
  have h0 : step^[0] 5419 = 5419 := rfl
  have h1 : step^[1] 5419 = 10837 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 5419) (by norm_num : 2 * 5419 - 1 = 10837))
  have h2 : step^[2] 5419 = 21673 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 10837) (by norm_num : 2 * 10837 - 1 = 21673))
  have h3 : step^[3] 5419 = 43345 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 21673) (by norm_num : 2 * 21673 - 1 = 43345))
  have h4 : step^[4] 5419 = 8669 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 43345 / 5 = 8669))
  have h5 : step^[5] 5419 = 17337 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 8669) (by norm_num : 2 * 8669 - 1 = 17337))
  have h6 : step^[6] 5419 = 5779 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 17337 / 3 = 5779))
  have h7 : step^[7] 5419 = 11557 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 5779) (by norm_num : 2 * 5779 - 1 = 11557))
  have h8 : step^[8] 5419 = 1651 := iter_succ_eq h7 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 11557 / 7 = 1651))
  have h9 : step^[9] 5419 = 127 := iter_succ_eq h8 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1651 / 13 = 127))
  have h10 : step^[10] 5419 = 253 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 127) (by norm_num : 2 * 127 - 1 = 253))
  have h11 : step^[11] 5419 = 23 := iter_succ_eq h10 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 253 / 11 = 23))
  have h12 : step^[12] 5419 = 45 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h13 : step^[13] 5419 = 15 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 45 / 3 = 15))
  have h14 : step^[14] 5419 = 5 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 15 / 3 = 5))
  have h15 : step^[15] 5419 = 9 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h16 : step^[16] 5419 = 3 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨16, Or.inl h16⟩

private theorem reach_7639 : ∃ k : ℕ, step^[k] 7639 = 3 ∨ step^[k] 7639 = 19 := by
  have h0 : step^[0] 7639 = 7639 := rfl
  have h1 : step^[1] 7639 = 15277 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 7639) (by norm_num : 2 * 7639 - 1 = 15277))
  have h2 : step^[2] 7639 = 30553 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 15277) (by norm_num : 2 * 15277 - 1 = 30553))
  have h3 : step^[3] 7639 = 61105 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 30553) (by norm_num : 2 * 30553 - 1 = 61105))
  have h4 : step^[4] 7639 = 12221 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 61105 / 5 = 12221))
  have h5 : step^[5] 7639 = 1111 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 12221 / 11 = 1111))
  have h6 : step^[6] 7639 = 101 := iter_succ_eq h5 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1111 / 11 = 101))
  have h7 : step^[7] 7639 = 201 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 101) (by norm_num : 2 * 101 - 1 = 201))
  have h8 : step^[8] 7639 = 67 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 201 / 3 = 67))
  have h9 : step^[9] 7639 = 133 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 67) (by norm_num : 2 * 67 - 1 = 133))
  have h10 : step^[10] 7639 = 19 := iter_succ_eq h9 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 133 / 7 = 19))
  exact ⟨10, Or.inr h10⟩

private theorem reach_9199 : ∃ k : ℕ, step^[k] 9199 = 3 ∨ step^[k] 9199 = 19 := by
  have h0 : step^[0] 9199 = 9199 := rfl
  have h1 : step^[1] 9199 = 18397 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 9199) (by norm_num : 2 * 9199 - 1 = 18397))
  have h2 : step^[2] 9199 = 36793 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 18397) (by norm_num : 2 * 18397 - 1 = 36793))
  have h3 : step^[3] 9199 = 73585 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 36793) (by norm_num : 2 * 36793 - 1 = 73585))
  have h4 : step^[4] 9199 = 14717 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 73585 / 5 = 14717))
  have h5 : step^[5] 9199 = 29433 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 14717) (by norm_num : 2 * 14717 - 1 = 29433))
  have h6 : step^[6] 9199 = 9811 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 29433 / 3 = 9811))
  have h7 : step^[7] 9199 = 19621 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 9811) (by norm_num : 2 * 9811 - 1 = 19621))
  have h8 : step^[8] 9199 = 2803 := iter_succ_eq h7 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 19621 / 7 = 2803))
  have h9 : step^[9] 9199 = 5605 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 2803) (by norm_num : 2 * 2803 - 1 = 5605))
  have h10 : step^[10] 9199 = 1121 := iter_succ_eq h9 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 5605 / 5 = 1121))
  have h11 : step^[11] 9199 = 59 := iter_succ_eq h10 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1121 / 19 = 59))
  have h12 : step^[12] 9199 = 117 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 59) (by norm_num : 2 * 59 - 1 = 117))
  have h13 : step^[13] 9199 = 39 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 117 / 3 = 39))
  have h14 : step^[14] 9199 = 13 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 39 / 3 = 13))
  have h15 : step^[15] 9199 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : step^[16] 9199 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 9199 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 9199 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem reach_9319 : ∃ k : ℕ, step^[k] 9319 = 3 ∨ step^[k] 9319 = 19 := by
  have h0 : step^[0] 9319 = 9319 := rfl
  have h1 : step^[1] 9319 = 18637 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 9319) (by norm_num : 2 * 9319 - 1 = 18637))
  have h2 : step^[2] 9319 = 37273 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 18637) (by norm_num : 2 * 18637 - 1 = 37273))
  have h3 : step^[3] 9319 = 74545 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 37273) (by norm_num : 2 * 37273 - 1 = 74545))
  have h4 : step^[4] 9319 = 14909 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 74545 / 5 = 14909))
  have h5 : step^[5] 9319 = 877 := iter_succ_eq h4 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 14909 / 17 = 877))
  have h6 : step^[6] 9319 = 1753 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 877) (by norm_num : 2 * 877 - 1 = 1753))
  have h7 : step^[7] 9319 = 3505 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 1753) (by norm_num : 2 * 1753 - 1 = 3505))
  have h8 : step^[8] 9319 = 701 := iter_succ_eq h7 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3505 / 5 = 701))
  have h9 : step^[9] 9319 = 1401 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 701) (by norm_num : 2 * 701 - 1 = 1401))
  have h10 : step^[10] 9319 = 467 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 1401 / 3 = 467))
  have h11 : step^[11] 9319 = 933 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 467) (by norm_num : 2 * 467 - 1 = 933))
  have h12 : step^[12] 9319 = 311 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 933 / 3 = 311))
  have h13 : step^[13] 9319 = 621 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 311) (by norm_num : 2 * 311 - 1 = 621))
  have h14 : step^[14] 9319 = 207 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 621 / 3 = 207))
  have h15 : step^[15] 9319 = 69 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 207 / 3 = 69))
  have h16 : step^[16] 9319 = 23 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 69 / 3 = 23))
  have h17 : step^[17] 9319 = 45 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 23) (by norm_num : 2 * 23 - 1 = 45))
  have h18 : step^[18] 9319 = 15 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 45 / 3 = 15))
  have h19 : step^[19] 9319 = 5 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 15 / 3 = 5))
  have h20 : step^[20] 9319 = 9 := iter_succ_eq h19 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h21 : step^[21] 9319 = 3 := iter_succ_eq h20 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨21, Or.inl h21⟩

private theorem reach_9739 : ∃ k : ℕ, step^[k] 9739 = 3 ∨ step^[k] 9739 = 19 := by
  have h0 : step^[0] 9739 = 9739 := rfl
  have h1 : step^[1] 9739 = 19477 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 9739) (by norm_num : 2 * 9739 - 1 = 19477))
  have h2 : step^[2] 9739 = 38953 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 19477) (by norm_num : 2 * 19477 - 1 = 38953))
  have h3 : step^[3] 9739 = 77905 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 38953) (by norm_num : 2 * 38953 - 1 = 77905))
  have h4 : step^[4] 9739 = 15581 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 77905 / 5 = 15581))
  have h5 : step^[5] 9739 = 31161 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 15581) (by norm_num : 2 * 15581 - 1 = 31161))
  have h6 : step^[6] 9739 = 10387 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 31161 / 3 = 10387))
  have h7 : step^[7] 9739 = 799 := iter_succ_eq h6 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 10387 / 13 = 799))
  have h8 : step^[8] 9739 = 47 := iter_succ_eq h7 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 799 / 17 = 47))
  have h9 : step^[9] 9739 = 93 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h10 : step^[10] 9739 = 31 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 93 / 3 = 31))
  have h11 : step^[11] 9739 = 61 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h12 : step^[12] 9739 = 121 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h13 : step^[13] 9739 = 11 := iter_succ_eq h12 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 121 / 11 = 11))
  have h14 : step^[14] 9739 = 21 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h15 : step^[15] 9739 = 7 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h16 : step^[16] 9739 = 13 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h17 : step^[17] 9739 = 25 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h18 : step^[18] 9739 = 5 := iter_succ_eq h17 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h19 : step^[19] 9739 = 9 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h20 : step^[20] 9739 = 3 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨20, Or.inl h20⟩

private theorem block_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
  interval_cases q
  · exact reach_19
  · exact reach_79
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_439
  · exact reach_499
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_619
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
  · exact reach_1279
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
private theorem block_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_2179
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
  · exact reach_3019
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
private theorem block_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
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
  · exact reach_4159
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_4639
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
private theorem block_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
  interval_cases q
  · exact reach_5419
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 103) (by norm_num) (by norm_num) (by norm_num))
private theorem block_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
  interval_cases q
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_7639
  · exact absurd hp2 (not_prime_of_fac (d := 89) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 113) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 97) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private theorem block_150_166 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 166)
    (hp : (60 * q + 19).Prime) (hp2 : (2 * (60 * q + 19) - 1).Prime)
    (hp4 : (4 * (60 * q + 19) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 19) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 19) = 3 ∨ step^[k] (60 * q + 19) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_9199
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_9319
  · exact absurd hp (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_9739
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private lemma mod60_eq (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h8 : 5 ∣ 8 * p - 7) (h4 : p % 4 = 3) : p % 60 = 19 := by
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
  have h5d : (8 * p - 7) % 5 = 0 := Nat.mod_eq_zero_of_dvd h8
  have hp5 : p % 5 = 4 := by
    have hlt : p % 5 < 5 := by omega
    interval_cases h : p % 5 <;> omega
  omega

private theorem reach_of_le (p : ℕ) (hle : p ≤ 10000) (hp : p.Prime) (hp2 : (2 * p - 1).Prime)
    (hp4 : (4 * p - 3).Prime) (h8 : 5 ∣ 8 * p - 7) (h4 : p % 4 = 3) :
    ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19 := by
  have hm := mod60_eq p hp hp2 hp4 h8 h4
  have hpq : p = 60 * (p / 60) + 19 := by omega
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

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → 5 ∣ 8 * p - 7 → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → 5 ∣ 8 * p - 7 → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

theorem H1_holds : H1 := fun p hle hp hp2 hp4 h8 h4 => reach_of_le p hle hp hp2 hp4 h8 h4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R4.H4 := by
  intro h1 h2 p hp hp2 hp4 h8 h4
  rcases Nat.lt_or_ge 10000 p with h | h
  · exact h2 p h hp hp2 hp4 h8 h4
  · exact h1 p h hp hp2 hp4 h8 h4

end OMA.R_oeis_a087717_R4_H4_R1
