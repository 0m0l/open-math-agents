import OMAReductions.R_oeis_a087717_R4
import Mathlib

/-! Threshold split for H1 of oeis-a087717.R4 at p = 10000 (mod 60 filter: p ≡ 1 mod 60). -/

namespace OMA.R_oeis_a087717_R4_H1_R1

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

private theorem reach_3061 : ∃ k : ℕ, step^[k] 3061 = 3 ∨ step^[k] 3061 = 19 := by
  have h0 : step^[0] 3061 = 3061 := rfl
  have h1 : step^[1] 3061 = 6121 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3061) (by norm_num : 2 * 3061 - 1 = 6121))
  have h2 : step^[2] 3061 = 12241 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6121) (by norm_num : 2 * 6121 - 1 = 12241))
  have h3 : step^[3] 3061 = 24481 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12241) (by norm_num : 2 * 12241 - 1 = 24481))
  have h4 : step^[4] 3061 = 48961 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 24481) (by norm_num : 2 * 24481 - 1 = 48961))
  have h5 : step^[5] 3061 = 4451 := iter_succ_eq h4 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 48961 / 11 = 4451))
  have h6 : step^[6] 3061 = 8901 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 4451) (by norm_num : 2 * 4451 - 1 = 8901))
  have h7 : step^[7] 3061 = 2967 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 8901 / 3 = 2967))
  have h8 : step^[8] 3061 = 989 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 2967 / 3 = 989))
  have h9 : step^[9] 3061 = 43 := iter_succ_eq h8 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 989 / 23 = 43))
  have h10 : step^[10] 3061 = 85 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 43) (by norm_num : 2 * 43 - 1 = 85))
  have h11 : step^[11] 3061 = 17 := iter_succ_eq h10 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 85 / 5 = 17))
  have h12 : step^[12] 3061 = 33 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h13 : step^[13] 3061 = 11 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h14 : step^[14] 3061 = 21 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h15 : step^[15] 3061 = 7 := iter_succ_eq h14 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h16 : step^[16] 3061 = 13 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h17 : step^[17] 3061 = 25 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h18 : step^[18] 3061 = 5 := iter_succ_eq h17 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h19 : step^[19] 3061 = 9 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h20 : step^[20] 3061 = 3 := iter_succ_eq h19 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨20, Or.inl h20⟩

private theorem reach_6841 : ∃ k : ℕ, step^[k] 6841 = 3 ∨ step^[k] 6841 = 19 := by
  have h0 : step^[0] 6841 = 6841 := rfl
  have h1 : step^[1] 6841 = 13681 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 6841) (by norm_num : 2 * 6841 - 1 = 13681))
  have h2 : step^[2] 6841 = 27361 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 13681) (by norm_num : 2 * 13681 - 1 = 27361))
  have h3 : step^[3] 6841 = 54721 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 27361) (by norm_num : 2 * 27361 - 1 = 54721))
  have h4 : step^[4] 6841 = 109441 := iter_succ_eq h3 (step_of_prime (by norm_num : Nat.Prime 54721) (by norm_num : 2 * 54721 - 1 = 109441))
  have h5 : step^[5] 6841 = 218881 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 109441) (by norm_num : 2 * 109441 - 1 = 218881))
  have h6 : step^[6] 6841 = 16837 := iter_succ_eq h5 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 218881 / 13 = 16837))
  have h7 : step^[7] 6841 = 149 := iter_succ_eq h6 (step_of_comp (d := 113) (by norm_num) (by norm_num) (fun q h2 hlt => by rcases Nat.lt_or_ge q 30 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 60 with h | h; exact (by interval_cases q <;> norm_num); rcases Nat.lt_or_ge q 90 with h | h; exact (by interval_cases q <;> norm_num); interval_cases q <;> norm_num) (by norm_num) (by norm_num : 16837 / 113 = 149))
  have h8 : step^[8] 6841 = 297 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 149) (by norm_num : 2 * 149 - 1 = 297))
  have h9 : step^[9] 6841 = 99 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 297 / 3 = 99))
  have h10 : step^[10] 6841 = 33 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 99 / 3 = 33))
  have h11 : step^[11] 6841 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h12 : step^[12] 6841 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : step^[13] 6841 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h14 : step^[14] 6841 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : step^[15] 6841 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : step^[16] 6841 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 6841 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 6841 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem block_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (by norm_num)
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
private theorem block_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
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
  · exact reach_3061
  · exact absurd hp2 (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
private theorem block_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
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
  · exact absurd h8 (not_prime_of_fac (d := 173) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_6841
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
private theorem block_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 113) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 89) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 173) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 131) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
private theorem block_150_166 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 166)
    (hp : (60 * q + 1).Prime) (hp2 : (2 * (60 * q + 1) - 1).Prime)
    (hp4 : (4 * (60 * q + 1) - 3).Prime) (h8 : (8 * (60 * q + 1) - 7).Prime) :
    ∃ k : ℕ, step^[k] (60 * q + 1) = 3 ∨ step^[k] (60 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 139) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 199) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private lemma mod60_eq (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h8 : (8 * p - 7).Prime) (h4 : p % 4 = 1) : p % 60 = 1 := by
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
    (hp4 : (4 * p - 3).Prime) (h8 : (8 * p - 7).Prime) (h4 : p % 4 = 1) :
    ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19 := by
  have hm := mod60_eq p hp hp2 hp4 h8 h4
  have hpq : p = 60 * (p / 60) + 1 := by omega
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

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

theorem H1_holds : H1 := fun p hle hp hp2 hp4 h8 h4 => reach_of_le p hle hp hp2 hp4 h8 h4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R4.H1 := by
  intro h1 h2 p hp hp2 hp4 h8 h4
  rcases Nat.lt_or_ge 10000 p with h | h
  · exact h2 p h hp hp2 hp4 h8 h4
  · exact h1 p h hp hp2 hp4 h8 h4

end OMA.R_oeis_a087717_R4_H1_R1
