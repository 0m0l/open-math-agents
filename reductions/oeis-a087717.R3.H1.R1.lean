import OMAReductions.R_oeis_a087717_R3
import Mathlib

/-! Threshold split for H1 of oeis-a087717.R3 at p = 5000 (mod 60 filter: p % 60 ∈ [1, 49]). -/

namespace OMA.R_oeis_a087717_R3_H1_R1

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

private theorem drop_3061 : ∃ j : ℕ, (step^[j]) 3061 < 3061 := by
  have h0 : step^[0] 3061 = 3061 := rfl
  have h1 : step^[1] 3061 = 6121 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3061) (by norm_num : 2 * 3061 - 1 = 6121))
  have h2 : step^[2] 3061 = 12241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6121) (by norm_num : 2 * 6121 - 1 = 12241))
  have h3 : step^[3] 3061 = 24481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12241) (by norm_num : 2 * 12241 - 1 = 24481))
  have h4 : step^[4] 3061 = 48961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 24481) (by norm_num : 2 * 24481 - 1 = 48961))
  have h5 : step^[5] 3061 = 4451 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 48961 / 11 = 4451))
  have h6 : step^[6] 3061 = 8901 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 4451) (by norm_num : 2 * 4451 - 1 = 8901))
  have h7 : step^[7] 3061 = 2967 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 8901 / 3 = 2967))
  exact ⟨7, by rw [h7]; norm_num⟩

private theorem drop_3181 : ∃ j : ℕ, (step^[j]) 3181 < 3181 := by
  have h0 : step^[0] 3181 = 3181 := rfl
  have h1 : step^[1] 3181 = 6361 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3181) (by norm_num : 2 * 3181 - 1 = 6361))
  have h2 : step^[2] 3181 = 12721 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6361) (by norm_num : 2 * 6361 - 1 = 12721))
  have h3 : step^[3] 3181 = 25441 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12721) (by norm_num : 2 * 12721 - 1 = 25441))
  have h4 : step^[4] 3181 = 1957 := iter_succ_eq h3 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25441 / 13 = 1957))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_4261 : ∃ j : ℕ, (step^[j]) 4261 < 4261 := by
  have h0 : step^[0] 4261 = 4261 := rfl
  have h1 : step^[1] 4261 = 8521 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4261) (by norm_num : 2 * 4261 - 1 = 8521))
  have h2 : step^[2] 4261 = 17041 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 8521) (by norm_num : 2 * 8521 - 1 = 17041))
  have h3 : step^[3] 4261 = 34081 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 17041) (by norm_num : 2 * 17041 - 1 = 34081))
  have h4 : step^[4] 4261 = 197 := iter_succ_eq h3 (step_of_comp (d := 173) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 90 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 120 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 150 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 34081 / 173 = 197))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_4621 : ∃ j : ℕ, (step^[j]) 4621 < 4621 := by
  have h0 : step^[0] 4621 = 4621 := rfl
  have h1 : step^[1] 4621 = 9241 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4621) (by norm_num : 2 * 4621 - 1 = 9241))
  have h2 : step^[2] 4621 = 18481 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9241) (by norm_num : 2 * 9241 - 1 = 18481))
  have h3 : step^[3] 4621 = 36961 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 18481) (by norm_num : 2 * 18481 - 1 = 36961))
  have h4 : step^[4] 4621 = 1607 := iter_succ_eq h3 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 36961 / 23 = 1607))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_4861 : ∃ j : ℕ, (step^[j]) 4861 < 4861 := by
  have h0 : step^[0] 4861 = 4861 := rfl
  have h1 : step^[1] 4861 = 9721 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 4861) (by norm_num : 2 * 4861 - 1 = 9721))
  have h2 : step^[2] 4861 = 19441 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 9721) (by norm_num : 2 * 9721 - 1 = 19441))
  have h3 : step^[3] 4861 = 38881 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 19441) (by norm_num : 2 * 19441 - 1 = 38881))
  have h4 : step^[4] 4861 = 659 := iter_succ_eq h3 (step_of_comp (d := 59) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 38881 / 59 = 659))
  exact ⟨4, by rw [h4]; norm_num⟩

private theorem drop_829 : ∃ j : ℕ, (step^[j]) 829 < 829 := by
  have h0 : step^[0] 829 = 829 := rfl
  have h1 : step^[1] 829 = 1657 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 829) (by norm_num : 2 * 829 - 1 = 1657))
  have h2 : step^[2] 829 = 3313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1657) (by norm_num : 2 * 1657 - 1 = 3313))
  have h3 : step^[3] 829 = 6625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 3313) (by norm_num : 2 * 3313 - 1 = 6625))
  have h4 : step^[4] 829 = 1325 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 6625 / 5 = 1325))
  have h5 : step^[5] 829 = 265 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1325 / 5 = 265))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_1069 : ∃ j : ℕ, (step^[j]) 1069 < 1069 := by
  have h0 : step^[0] 1069 = 1069 := rfl
  have h1 : step^[1] 1069 = 2137 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1069) (by norm_num : 2 * 1069 - 1 = 2137))
  have h2 : step^[2] 1069 = 4273 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2137) (by norm_num : 2 * 2137 - 1 = 4273))
  have h3 : step^[3] 1069 = 8545 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 4273) (by norm_num : 2 * 4273 - 1 = 8545))
  have h4 : step^[4] 1069 = 1709 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 8545 / 5 = 1709))
  have h5 : step^[5] 1069 = 3417 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 1709) (by norm_num : 2 * 1709 - 1 = 3417))
  have h6 : step^[6] 1069 = 1139 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 3417 / 3 = 1139))
  have h7 : step^[7] 1069 = 67 := iter_succ_eq h6 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1139 / 17 = 67))
  exact ⟨7, by rw [h7]; norm_num⟩

private theorem drop_2089 : ∃ j : ℕ, (step^[j]) 2089 < 2089 := by
  have h0 : step^[0] 2089 = 2089 := rfl
  have h1 : step^[1] 2089 = 4177 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2089) (by norm_num : 2 * 2089 - 1 = 4177))
  have h2 : step^[2] 2089 = 8353 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4177) (by norm_num : 2 * 4177 - 1 = 8353))
  have h3 : step^[3] 2089 = 16705 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8353) (by norm_num : 2 * 8353 - 1 = 16705))
  have h4 : step^[4] 2089 = 3341 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 16705 / 5 = 3341))
  have h5 : step^[5] 2089 = 257 := iter_succ_eq h4 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3341 / 13 = 257))
  exact ⟨5, by rw [h5]; norm_num⟩

private theorem drop_3109 : ∃ j : ℕ, (step^[j]) 3109 < 3109 := by
  have h0 : step^[0] 3109 = 3109 := rfl
  have h1 : step^[1] 3109 = 6217 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3109) (by norm_num : 2 * 3109 - 1 = 6217))
  have h2 : step^[2] 3109 = 12433 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6217) (by norm_num : 2 * 6217 - 1 = 12433))
  have h3 : step^[3] 3109 = 24865 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12433) (by norm_num : 2 * 12433 - 1 = 24865))
  have h4 : step^[4] 3109 = 4973 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 24865 / 5 = 4973))
  have h5 : step^[5] 3109 = 9945 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 4973) (by norm_num : 2 * 4973 - 1 = 9945))
  have h6 : step^[6] 3109 = 3315 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9945 / 3 = 3315))
  have h7 : step^[7] 3109 = 1105 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 3315 / 3 = 1105))
  exact ⟨7, by rw [h7]; norm_num⟩

private theorem drop_3769 : ∃ j : ℕ, (step^[j]) 3769 < 3769 := by
  have h0 : step^[0] 3769 = 3769 := rfl
  have h1 : step^[1] 3769 = 7537 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3769) (by norm_num : 2 * 3769 - 1 = 7537))
  have h2 : step^[2] 3769 = 15073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 7537) (by norm_num : 2 * 7537 - 1 = 15073))
  have h3 : step^[3] 3769 = 30145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 15073) (by norm_num : 2 * 15073 - 1 = 30145))
  have h4 : step^[4] 3769 = 6029 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 30145 / 5 = 6029))
  have h5 : step^[5] 3769 = 12057 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6029) (by norm_num : 2 * 6029 - 1 = 12057))
  have h6 : step^[6] 3769 = 4019 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 12057 / 3 = 4019))
  have h7 : step^[7] 3769 = 8037 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 4019) (by norm_num : 2 * 4019 - 1 = 8037))
  have h8 : step^[8] 3769 = 2679 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 8037 / 3 = 2679))
  exact ⟨8, by rw [h8]; norm_num⟩

private theorem block_1_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (hgt : 19 < 60 * q + 1) :
    ∃ j : ℕ, (step^[j]) (60 * q + 1) < 60 * q + 1 := by
  interval_cases q
  · omega
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
private theorem block_1_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (hgt : 19 < 60 * q + 1) :
    ∃ j : ℕ, (step^[j]) (60 * q + 1) < 60 * q + 1 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_3061
  · exact absurd hp2 (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_3181
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
private theorem block_1_60_83 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 83)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (hgt : 19 < 60 * q + 1) :
    ∃ j : ℕ, (step^[j]) (60 * q + 1) < 60 * q + 1 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_4261
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_4621
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_4861
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private theorem drop_mod_1 (p : ℕ) (hle : p ≤ 5000) (hgt : 19 < p) (hm : p % 60 = 1)
    (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime) :
    ∃ j : ℕ, (step^[j]) p < p := by
  have hpq : p = 60 * (p / 60) + 1 := by omega
  rw [hpq] at hp hp2 hp4 hgt ⊢
  set q := p / 60
  have hq : q ≤ 83 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_1_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_1_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  exact block_1_60_83 q (by omega) hq hp hp2 hp4 hgt

private theorem block_49_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (hgt : 19 < 60 * q + 49) :
    ∃ j : ℕ, (step^[j]) (60 * q + 49) < 60 * q + 49 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_829
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_1069
  · exact absurd hp2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_49_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (hgt : 19 < 60 * q + 49) :
    ∃ j : ℕ, (step^[j]) (60 * q + 49) < 60 * q + 49 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_2089
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_3109
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
private theorem block_49_60_82 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 82)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (hgt : 19 < 60 * q + 49) :
    ∃ j : ℕ, (step^[j]) (60 * q + 49) < 60 * q + 49 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact drop_3769
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
private theorem drop_mod_49 (p : ℕ) (hle : p ≤ 5000) (hgt : 19 < p) (hm : p % 60 = 49)
    (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime) :
    ∃ j : ℕ, (step^[j]) p < p := by
  have hpq : p = 60 * (p / 60) + 49 := by omega
  rw [hpq] at hp hp2 hp4 hgt ⊢
  set q := p / 60
  have hq : q ≤ 82 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_49_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_49_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp hp2 hp4 hgt
  exact block_49_60_82 q (by omega) hq hp hp2 hp4 hgt

private lemma mod60_cases (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h4 : p % 4 = 1) (hgt : 19 < p) : p % 60 = 1 ∨ p % 60 = 49 := by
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

def H1 : Prop := ∀ p : ℕ, p ≤ 5000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 → 19 < p → ∃ j : ℕ, (step^[j]) p < p
def H2 : Prop := ∀ p : ℕ, 5000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 → 19 < p → ∃ j : ℕ, (step^[j]) p < p

theorem H1_holds : H1 := by
  intro p hle hp hp2 hp4 h4 hgt
  rcases mod60_cases p hp hp2 hp4 h4 hgt with hm | hm
  · exact drop_mod_1 p hle hgt hm hp hp2 hp4
  · exact drop_mod_49 p hle hgt hm hp hp2 hp4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R3.H1 := by
  intro h1 h2 p hp hp2 hp4 h4 hgt
  rcases Nat.lt_or_ge 5000 p with h | h
  · exact h2 p h hp hp2 hp4 h4 hgt
  · exact h1 p h hp hp2 hp4 h4 hgt

end OMA.R_oeis_a087717_R3_H1_R1
