import OMAReductions.R_oeis_a087717_R4
import Mathlib

/-! Threshold split for H3 of oeis-a087717.R4 at p = 10000 (mod 60 filter: p ≡ 49 mod 60). -/

namespace OMA.R_oeis_a087717_R4_H3_R1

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

private theorem reach_829 : ∃ k : ℕ, step^[k] 829 = 3 ∨ step^[k] 829 = 19 := by
  have h0 : step^[0] 829 = 829 := rfl
  have h1 : step^[1] 829 = 1657 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 829) (by norm_num : 2 * 829 - 1 = 1657))
  have h2 : step^[2] 829 = 3313 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 1657) (by norm_num : 2 * 1657 - 1 = 3313))
  have h3 : step^[3] 829 = 6625 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 3313) (by norm_num : 2 * 3313 - 1 = 6625))
  have h4 : step^[4] 829 = 1325 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 6625 / 5 = 1325))
  have h5 : step^[5] 829 = 265 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1325 / 5 = 265))
  have h6 : step^[6] 829 = 53 := iter_succ_eq h5 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 265 / 5 = 53))
  have h7 : step^[7] 829 = 105 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 53) (by norm_num : 2 * 53 - 1 = 105))
  have h8 : step^[8] 829 = 35 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 105 / 3 = 35))
  have h9 : step^[9] 829 = 7 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 35 / 5 = 7))
  have h10 : step^[10] 829 = 13 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h11 : step^[11] 829 = 25 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h12 : step^[12] 829 = 5 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h13 : step^[13] 829 = 9 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h14 : step^[14] 829 = 3 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨14, Or.inl h14⟩

private theorem reach_1069 : ∃ k : ℕ, step^[k] 1069 = 3 ∨ step^[k] 1069 = 19 := by
  have h0 : step^[0] 1069 = 1069 := rfl
  have h1 : step^[1] 1069 = 2137 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 1069) (by norm_num : 2 * 1069 - 1 = 2137))
  have h2 : step^[2] 1069 = 4273 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 2137) (by norm_num : 2 * 2137 - 1 = 4273))
  have h3 : step^[3] 1069 = 8545 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 4273) (by norm_num : 2 * 4273 - 1 = 8545))
  have h4 : step^[4] 1069 = 1709 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 8545 / 5 = 1709))
  have h5 : step^[5] 1069 = 3417 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 1709) (by norm_num : 2 * 1709 - 1 = 3417))
  have h6 : step^[6] 1069 = 1139 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 3417 / 3 = 1139))
  have h7 : step^[7] 1069 = 67 := iter_succ_eq h6 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1139 / 17 = 67))
  have h8 : step^[8] 1069 = 133 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 67) (by norm_num : 2 * 67 - 1 = 133))
  have h9 : step^[9] 1069 = 19 := iter_succ_eq h8 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 133 / 7 = 19))
  exact ⟨9, Or.inr h9⟩

private theorem reach_2089 : ∃ k : ℕ, step^[k] 2089 = 3 ∨ step^[k] 2089 = 19 := by
  have h0 : step^[0] 2089 = 2089 := rfl
  have h1 : step^[1] 2089 = 4177 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 2089) (by norm_num : 2 * 2089 - 1 = 4177))
  have h2 : step^[2] 2089 = 8353 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 4177) (by norm_num : 2 * 4177 - 1 = 8353))
  have h3 : step^[3] 2089 = 16705 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 8353) (by norm_num : 2 * 8353 - 1 = 16705))
  have h4 : step^[4] 2089 = 3341 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 16705 / 5 = 3341))
  have h5 : step^[5] 2089 = 257 := iter_succ_eq h4 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 3341 / 13 = 257))
  have h6 : step^[6] 2089 = 513 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 257) (by norm_num : 2 * 257 - 1 = 513))
  have h7 : step^[7] 2089 = 171 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 513 / 3 = 171))
  have h8 : step^[8] 2089 = 57 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 171 / 3 = 57))
  have h9 : step^[9] 2089 = 19 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 57 / 3 = 19))
  exact ⟨9, Or.inr h9⟩

private theorem reach_3109 : ∃ k : ℕ, step^[k] 3109 = 3 ∨ step^[k] 3109 = 19 := by
  have h0 : step^[0] 3109 = 3109 := rfl
  have h1 : step^[1] 3109 = 6217 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3109) (by norm_num : 2 * 3109 - 1 = 6217))
  have h2 : step^[2] 3109 = 12433 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 6217) (by norm_num : 2 * 6217 - 1 = 12433))
  have h3 : step^[3] 3109 = 24865 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 12433) (by norm_num : 2 * 12433 - 1 = 24865))
  have h4 : step^[4] 3109 = 4973 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 24865 / 5 = 4973))
  have h5 : step^[5] 3109 = 9945 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 4973) (by norm_num : 2 * 4973 - 1 = 9945))
  have h6 : step^[6] 3109 = 3315 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9945 / 3 = 3315))
  have h7 : step^[7] 3109 = 1105 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 3315 / 3 = 1105))
  have h8 : step^[8] 3109 = 221 := iter_succ_eq h7 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1105 / 5 = 221))
  have h9 : step^[9] 3109 = 17 := iter_succ_eq h8 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 221 / 13 = 17))
  have h10 : step^[10] 3109 = 33 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 17) (by norm_num : 2 * 17 - 1 = 33))
  have h11 : step^[11] 3109 = 11 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 33 / 3 = 11))
  have h12 : step^[12] 3109 = 21 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h13 : step^[13] 3109 = 7 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h14 : step^[14] 3109 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : step^[15] 3109 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : step^[16] 3109 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 3109 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 3109 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem reach_3769 : ∃ k : ℕ, step^[k] 3769 = 3 ∨ step^[k] 3769 = 19 := by
  have h0 : step^[0] 3769 = 3769 := rfl
  have h1 : step^[1] 3769 = 7537 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 3769) (by norm_num : 2 * 3769 - 1 = 7537))
  have h2 : step^[2] 3769 = 15073 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 7537) (by norm_num : 2 * 7537 - 1 = 15073))
  have h3 : step^[3] 3769 = 30145 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 15073) (by norm_num : 2 * 15073 - 1 = 30145))
  have h4 : step^[4] 3769 = 6029 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 30145 / 5 = 6029))
  have h5 : step^[5] 3769 = 12057 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 6029) (by norm_num : 2 * 6029 - 1 = 12057))
  have h6 : step^[6] 3769 = 4019 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 12057 / 3 = 4019))
  have h7 : step^[7] 3769 = 8037 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 4019) (by norm_num : 2 * 4019 - 1 = 8037))
  have h8 : step^[8] 3769 = 2679 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 8037 / 3 = 2679))
  have h9 : step^[9] 3769 = 893 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 2679 / 3 = 893))
  have h10 : step^[10] 3769 = 47 := iter_succ_eq h9 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 893 / 19 = 47))
  have h11 : step^[11] 3769 = 93 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h12 : step^[12] 3769 = 31 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 93 / 3 = 31))
  have h13 : step^[13] 3769 = 61 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h14 : step^[14] 3769 = 121 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h15 : step^[15] 3769 = 11 := iter_succ_eq h14 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 121 / 11 = 11))
  have h16 : step^[16] 3769 = 21 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h17 : step^[17] 3769 = 7 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h18 : step^[18] 3769 = 13 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h19 : step^[19] 3769 = 25 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h20 : step^[20] 3769 = 5 := iter_succ_eq h19 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h21 : step^[21] 3769 = 9 := iter_succ_eq h20 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h22 : step^[22] 3769 = 3 := iter_succ_eq h21 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨22, Or.inl h22⟩

private theorem reach_5749 : ∃ k : ℕ, step^[k] 5749 = 3 ∨ step^[k] 5749 = 19 := by
  have h0 : step^[0] 5749 = 5749 := rfl
  have h1 : step^[1] 5749 = 11497 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 5749) (by norm_num : 2 * 5749 - 1 = 11497))
  have h2 : step^[2] 5749 = 22993 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 11497) (by norm_num : 2 * 11497 - 1 = 22993))
  have h3 : step^[3] 5749 = 45985 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 22993) (by norm_num : 2 * 22993 - 1 = 45985))
  have h4 : step^[4] 5749 = 9197 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 45985 / 5 = 9197))
  have h5 : step^[5] 5749 = 541 := iter_succ_eq h4 (step_of_comp (d := 17) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 9197 / 17 = 541))
  have h6 : step^[6] 5749 = 1081 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 541) (by norm_num : 2 * 541 - 1 = 1081))
  have h7 : step^[7] 5749 = 47 := iter_succ_eq h6 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1081 / 23 = 47))
  have h8 : step^[8] 5749 = 93 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h9 : step^[9] 5749 = 31 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 93 / 3 = 31))
  have h10 : step^[10] 5749 = 61 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h11 : step^[11] 5749 = 121 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h12 : step^[12] 5749 = 11 := iter_succ_eq h11 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 121 / 11 = 11))
  have h13 : step^[13] 5749 = 21 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h14 : step^[14] 5749 = 7 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h15 : step^[15] 5749 = 13 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h16 : step^[16] 5749 = 25 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h17 : step^[17] 5749 = 5 := iter_succ_eq h16 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h18 : step^[18] 5749 = 9 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h19 : step^[19] 5749 = 3 := iter_succ_eq h18 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨19, Or.inl h19⟩

private theorem reach_6709 : ∃ k : ℕ, step^[k] 6709 = 3 ∨ step^[k] 6709 = 19 := by
  have h0 : step^[0] 6709 = 6709 := rfl
  have h1 : step^[1] 6709 = 13417 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 6709) (by norm_num : 2 * 6709 - 1 = 13417))
  have h2 : step^[2] 6709 = 26833 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 13417) (by norm_num : 2 * 13417 - 1 = 26833))
  have h3 : step^[3] 6709 = 53665 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 26833) (by norm_num : 2 * 26833 - 1 = 53665))
  have h4 : step^[4] 6709 = 10733 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 53665 / 5 = 10733))
  have h5 : step^[5] 6709 = 21465 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 10733) (by norm_num : 2 * 10733 - 1 = 21465))
  have h6 : step^[6] 6709 = 7155 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21465 / 3 = 7155))
  have h7 : step^[7] 6709 = 2385 := iter_succ_eq h6 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 7155 / 3 = 2385))
  have h8 : step^[8] 6709 = 795 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 2385 / 3 = 795))
  have h9 : step^[9] 6709 = 265 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 795 / 3 = 265))
  have h10 : step^[10] 6709 = 53 := iter_succ_eq h9 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 265 / 5 = 53))
  have h11 : step^[11] 6709 = 105 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 53) (by norm_num : 2 * 53 - 1 = 105))
  have h12 : step^[12] 6709 = 35 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 105 / 3 = 35))
  have h13 : step^[13] 6709 = 7 := iter_succ_eq h12 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 35 / 5 = 7))
  have h14 : step^[14] 6709 = 13 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h15 : step^[15] 6709 = 25 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h16 : step^[16] 6709 = 5 := iter_succ_eq h15 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h17 : step^[17] 6709 = 9 := iter_succ_eq h16 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h18 : step^[18] 6709 = 3 := iter_succ_eq h17 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨18, Or.inl h18⟩

private theorem reach_7369 : ∃ k : ℕ, step^[k] 7369 = 3 ∨ step^[k] 7369 = 19 := by
  have h0 : step^[0] 7369 = 7369 := rfl
  have h1 : step^[1] 7369 = 14737 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 7369) (by norm_num : 2 * 7369 - 1 = 14737))
  have h2 : step^[2] 7369 = 29473 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 14737) (by norm_num : 2 * 14737 - 1 = 29473))
  have h3 : step^[3] 7369 = 58945 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 29473) (by norm_num : 2 * 29473 - 1 = 58945))
  have h4 : step^[4] 7369 = 11789 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 58945 / 5 = 11789))
  have h5 : step^[5] 7369 = 23577 := iter_succ_eq h4 (step_of_prime (by norm_num : Nat.Prime 11789) (by norm_num : 2 * 11789 - 1 = 23577))
  have h6 : step^[6] 7369 = 7859 := iter_succ_eq h5 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 23577 / 3 = 7859))
  have h7 : step^[7] 7369 = 271 := iter_succ_eq h6 (step_of_comp (d := 29) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 7859 / 29 = 271))
  have h8 : step^[8] 7369 = 541 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 271) (by norm_num : 2 * 271 - 1 = 541))
  have h9 : step^[9] 7369 = 1081 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 541) (by norm_num : 2 * 541 - 1 = 1081))
  have h10 : step^[10] 7369 = 47 := iter_succ_eq h9 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1081 / 23 = 47))
  have h11 : step^[11] 7369 = 93 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 47) (by norm_num : 2 * 47 - 1 = 93))
  have h12 : step^[12] 7369 = 31 := iter_succ_eq h11 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 93 / 3 = 31))
  have h13 : step^[13] 7369 = 61 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 31) (by norm_num : 2 * 31 - 1 = 61))
  have h14 : step^[14] 7369 = 121 := iter_succ_eq h13 (step_of_prime (by norm_num : Nat.Prime 61) (by norm_num : 2 * 61 - 1 = 121))
  have h15 : step^[15] 7369 = 11 := iter_succ_eq h14 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 121 / 11 = 11))
  have h16 : step^[16] 7369 = 21 := iter_succ_eq h15 (step_of_prime (by norm_num : Nat.Prime 11) (by norm_num : 2 * 11 - 1 = 21))
  have h17 : step^[17] 7369 = 7 := iter_succ_eq h16 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 21 / 3 = 7))
  have h18 : step^[18] 7369 = 13 := iter_succ_eq h17 (step_of_prime (by norm_num : Nat.Prime 7) (by norm_num : 2 * 7 - 1 = 13))
  have h19 : step^[19] 7369 = 25 := iter_succ_eq h18 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h20 : step^[20] 7369 = 5 := iter_succ_eq h19 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h21 : step^[21] 7369 = 9 := iter_succ_eq h20 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h22 : step^[22] 7369 = 3 := iter_succ_eq h21 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨22, Or.inl h22⟩

private theorem reach_8209 : ∃ k : ℕ, step^[k] 8209 = 3 ∨ step^[k] 8209 = 19 := by
  have h0 : step^[0] 8209 = 8209 := rfl
  have h1 : step^[1] 8209 = 16417 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 8209) (by norm_num : 2 * 8209 - 1 = 16417))
  have h2 : step^[2] 8209 = 32833 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 16417) (by norm_num : 2 * 16417 - 1 = 32833))
  have h3 : step^[3] 8209 = 65665 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 32833) (by norm_num : 2 * 32833 - 1 = 65665))
  have h4 : step^[4] 8209 = 13133 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 65665 / 5 = 13133))
  have h5 : step^[5] 8209 = 571 := iter_succ_eq h4 (step_of_comp (d := 23) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 13133 / 23 = 571))
  have h6 : step^[6] 8209 = 1141 := iter_succ_eq h5 (step_of_prime (by norm_num : Nat.Prime 571) (by norm_num : 2 * 571 - 1 = 1141))
  have h7 : step^[7] 8209 = 163 := iter_succ_eq h6 (step_of_comp (d := 7) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1141 / 7 = 163))
  have h8 : step^[8] 8209 = 325 := iter_succ_eq h7 (step_of_prime (by norm_num : Nat.Prime 163) (by norm_num : 2 * 163 - 1 = 325))
  have h9 : step^[9] 8209 = 65 := iter_succ_eq h8 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 325 / 5 = 65))
  have h10 : step^[10] 8209 = 13 := iter_succ_eq h9 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 65 / 5 = 13))
  have h11 : step^[11] 8209 = 25 := iter_succ_eq h10 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h12 : step^[12] 8209 = 5 := iter_succ_eq h11 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h13 : step^[13] 8209 = 9 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h14 : step^[14] 8209 = 3 := iter_succ_eq h13 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨14, Or.inl h14⟩

private theorem reach_8629 : ∃ k : ℕ, step^[k] 8629 = 3 ∨ step^[k] 8629 = 19 := by
  have h0 : step^[0] 8629 = 8629 := rfl
  have h1 : step^[1] 8629 = 17257 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 8629) (by norm_num : 2 * 8629 - 1 = 17257))
  have h2 : step^[2] 8629 = 34513 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 17257) (by norm_num : 2 * 17257 - 1 = 34513))
  have h3 : step^[3] 8629 = 69025 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 34513) (by norm_num : 2 * 34513 - 1 = 69025))
  have h4 : step^[4] 8629 = 13805 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 69025 / 5 = 13805))
  have h5 : step^[5] 8629 = 2761 := iter_succ_eq h4 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 13805 / 5 = 2761))
  have h6 : step^[6] 8629 = 251 := iter_succ_eq h5 (step_of_comp (d := 11) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 2761 / 11 = 251))
  have h7 : step^[7] 8629 = 501 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 251) (by norm_num : 2 * 251 - 1 = 501))
  have h8 : step^[8] 8629 = 167 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 501 / 3 = 167))
  have h9 : step^[9] 8629 = 333 := iter_succ_eq h8 (step_of_prime (by norm_num : Nat.Prime 167) (by norm_num : 2 * 167 - 1 = 333))
  have h10 : step^[10] 8629 = 111 := iter_succ_eq h9 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 333 / 3 = 111))
  have h11 : step^[11] 8629 = 37 := iter_succ_eq h10 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 111 / 3 = 37))
  have h12 : step^[12] 8629 = 73 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 37) (by norm_num : 2 * 37 - 1 = 73))
  have h13 : step^[13] 8629 = 145 := iter_succ_eq h12 (step_of_prime (by norm_num : Nat.Prime 73) (by norm_num : 2 * 73 - 1 = 145))
  have h14 : step^[14] 8629 = 29 := iter_succ_eq h13 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 145 / 5 = 29))
  have h15 : step^[15] 8629 = 57 := iter_succ_eq h14 (step_of_prime (by norm_num : Nat.Prime 29) (by norm_num : 2 * 29 - 1 = 57))
  have h16 : step^[16] 8629 = 19 := iter_succ_eq h15 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 57 / 3 = 19))
  exact ⟨16, Or.inr h16⟩

private theorem reach_9109 : ∃ k : ℕ, step^[k] 9109 = 3 ∨ step^[k] 9109 = 19 := by
  have h0 : step^[0] 9109 = 9109 := rfl
  have h1 : step^[1] 9109 = 18217 := iter_succ_eq h0 (step_of_prime (by norm_num : Nat.Prime 9109) (by norm_num : 2 * 9109 - 1 = 18217))
  have h2 : step^[2] 9109 = 36433 := iter_succ_eq h1 (step_of_prime (by norm_num : Nat.Prime 18217) (by norm_num : 2 * 18217 - 1 = 36433))
  have h3 : step^[3] 9109 = 72865 := iter_succ_eq h2 (step_of_prime (by norm_num : Nat.Prime 36433) (by norm_num : 2 * 36433 - 1 = 72865))
  have h4 : step^[4] 9109 = 14573 := iter_succ_eq h3 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 72865 / 5 = 14573))
  have h5 : step^[5] 9109 = 1121 := iter_succ_eq h4 (step_of_comp (d := 13) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 14573 / 13 = 1121))
  have h6 : step^[6] 9109 = 59 := iter_succ_eq h5 (step_of_comp (d := 19) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 1121 / 19 = 59))
  have h7 : step^[7] 9109 = 117 := iter_succ_eq h6 (step_of_prime (by norm_num : Nat.Prime 59) (by norm_num : 2 * 59 - 1 = 117))
  have h8 : step^[8] 9109 = 39 := iter_succ_eq h7 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 117 / 3 = 39))
  have h9 : step^[9] 9109 = 13 := iter_succ_eq h8 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 39 / 3 = 13))
  have h10 : step^[10] 9109 = 25 := iter_succ_eq h9 (step_of_prime (by norm_num : Nat.Prime 13) (by norm_num : 2 * 13 - 1 = 25))
  have h11 : step^[11] 9109 = 5 := iter_succ_eq h10 (step_of_comp (d := 5) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q <;> norm_num) (by norm_num) (by norm_num : 25 / 5 = 5))
  have h12 : step^[12] 9109 = 9 := iter_succ_eq h11 (step_of_prime (by norm_num : Nat.Prime 5) (by norm_num : 2 * 5 - 1 = 9))
  have h13 : step^[13] 9109 = 3 := iter_succ_eq h12 (step_of_comp (d := 3) (by norm_num) (by norm_num) (fun q h2 hlt => by interval_cases q; norm_num) (by norm_num) (by norm_num : 9 / 3 = 3))
  exact ⟨13, Or.inl h13⟩

private theorem block_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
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
  · exact reach_829
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_1069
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
private theorem block_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_2089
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
  · exact reach_3109
  · exact absurd hp4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
private theorem block_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_3769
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
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private theorem block_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
  interval_cases q
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_5749
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_6709
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_7369
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_8209
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_8629
  · exact absurd hp4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 89) (by norm_num) (by norm_num) (by norm_num))
private theorem block_150_165 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 165)
    (hp : (60 * q + 49).Prime) (hp2 : (2 * (60 * q + 49) - 1).Prime)
    (hp4 : (4 * (60 * q + 49) - 3).Prime) (h8 : 5 ∣ 8 * (60 * q + 49) - 7) :
    ∃ k : ℕ, step^[k] (60 * q + 49) = 3 ∨ step^[k] (60 * q + 49) = 19 := by
  interval_cases q
  · exact absurd hp4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_9109
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 97) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp2 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
private lemma mod60_eq (p : ℕ) (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hp4 : (4 * p - 3).Prime)
    (h8 : 5 ∣ 8 * p - 7) (h4 : p % 4 = 1) : p % 60 = 49 := by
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
    (hp4 : (4 * p - 3).Prime) (h8 : 5 ∣ 8 * p - 7) (h4 : p % 4 = 1) :
    ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19 := by
  have hm := mod60_eq p hp hp2 hp4 h8 h4
  have hpq : p = 60 * (p / 60) + 49 := by omega
  rw [hpq] at hp hp2 hp4 h8 ⊢
  set q := p / 60
  have hq : q ≤ 165 := by omega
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
  exact block_150_165 q (by omega) hq hp hp2 hp4 h8

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → 5 ∣ 8 * p - 7 → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → 5 ∣ 8 * p - 7 → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

theorem H1_holds : H1 := fun p hle hp hp2 hp4 h8 h4 => reach_of_le p hle hp hp2 hp4 h8 h4

theorem main : H1 → H2 → OMA.R_oeis_a087717_R4.H3 := by
  intro h1 h2 p hp hp2 hp4 h8 h4
  rcases Nat.lt_or_ge 10000 p with h | h
  · exact h2 p h hp hp2 hp4 h8 h4
  · exact h1 p h hp hp2 hp4 h8 h4

end OMA.R_oeis_a087717_R4_H3_R1
