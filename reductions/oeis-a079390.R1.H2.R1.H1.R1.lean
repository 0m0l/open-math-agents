import OMAReductions.R_oeis_a079390_R1_H2_R1
import Mathlib

/-! Threshold split for H1 of oeis-a079390.R1.H2.R1 at n = 302 (42 prime/composite cases in [3, 302]). -/

namespace OMA.R_oeis_a079390_R1_H2_R1_H1_R1

private theorem case_7 : ∃ r : ℕ, 2 < r ∧ r < 7 ∧ r.Prime ∧ (r + 2).Prime ∧ 7 * (7 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (7 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_13 : ∃ r : ℕ, 2 < r ∧ r < 13 ∧ r.Prime ∧ (r + 2).Prime ∧ 13 * (13 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (13 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_19 : ∃ r : ℕ, 2 < r ∧ r < 19 ∧ r.Prime ∧ (r + 2).Prime ∧ 19 * (19 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (19 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_23 : ∃ r : ℕ, 2 < r ∧ r < 23 ∧ r.Prime ∧ (r + 2).Prime ∧ 23 * (23 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (23 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_31 : ∃ r : ℕ, 2 < r ∧ r < 31 ∧ r.Prime ∧ (r + 2).Prime ∧ 31 * (31 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (31 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_37 : ∃ r : ℕ, 2 < r ∧ r < 37 ∧ r.Prime ∧ (r + 2).Prime ∧ 37 * (37 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (37 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_43 : ∃ r : ℕ, 2 < r ∧ r < 43 ∧ r.Prime ∧ (r + 2).Prime ∧ 43 * (43 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (43 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_47 : ∃ r : ℕ, 2 < r ∧ r < 47 ∧ r.Prime ∧ (r + 2).Prime ∧ 47 * (47 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (47 + 2).minFac ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_53 : ∃ r : ℕ, 2 < r ∧ r < 53 ∧ r.Prime ∧ (r + 2).Prime ∧ 53 * (53 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (53 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_61 : ∃ r : ℕ, 2 < r ∧ r < 61 ∧ r.Prime ∧ (r + 2).Prime ∧ 61 * (61 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (61 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_67 : ∃ r : ℕ, 2 < r ∧ r < 67 ∧ r.Prime ∧ (r + 2).Prime ∧ 67 * (67 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (67 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_73 : ∃ r : ℕ, 2 < r ∧ r < 73 ∧ r.Prime ∧ (r + 2).Prime ∧ 73 * (73 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (73 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_79 : ∃ r : ℕ, 2 < r ∧ r < 79 ∧ r.Prime ∧ (r + 2).Prime ∧ 79 * (79 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (79 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_83 : ∃ r : ℕ, 2 < r ∧ r < 83 ∧ r.Prime ∧ (r + 2).Prime ∧ 83 * (83 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (83 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_89 : ∃ r : ℕ, 2 < r ∧ r < 89 ∧ r.Prime ∧ (r + 2).Prime ∧ 89 * (89 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (89 + 2).minFac ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_97 : ∃ r : ℕ, 2 < r ∧ r < 97 ∧ r.Prime ∧ (r + 2).Prime ∧ 97 * (97 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (97 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_103 : ∃ r : ℕ, 2 < r ∧ r < 103 ∧ r.Prime ∧ (r + 2).Prime ∧ 103 * (103 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (103 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨101, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_109 : ∃ r : ℕ, 2 < r ∧ r < 109 ∧ r.Prime ∧ (r + 2).Prime ∧ 109 * (109 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (109 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_113 : ∃ r : ℕ, 2 < r ∧ r < 113 ∧ r.Prime ∧ (r + 2).Prime ∧ 113 * (113 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (113 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_127 : ∃ r : ℕ, 2 < r ∧ r < 127 ∧ r.Prime ∧ (r + 2).Prime ∧ 127 * (127 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (127 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_131 : ∃ r : ℕ, 2 < r ∧ r < 131 ∧ r.Prime ∧ (r + 2).Prime ∧ 131 * (131 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (131 + 2).minFac ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_139 : ∃ r : ℕ, 2 < r ∧ r < 139 ∧ r.Prime ∧ (r + 2).Prime ∧ 139 * (139 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (139 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_151 : ∃ r : ℕ, 2 < r ∧ r < 151 ∧ r.Prime ∧ (r + 2).Prime ∧ 151 * (151 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (151 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_157 : ∃ r : ℕ, 2 < r ∧ r < 157 ∧ r.Prime ∧ (r + 2).Prime ∧ 157 * (157 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (157 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_163 : ∃ r : ℕ, 2 < r ∧ r < 163 ∧ r.Prime ∧ (r + 2).Prime ∧ 163 * (163 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (163 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_167 : ∃ r : ℕ, 2 < r ∧ r < 167 ∧ r.Prime ∧ (r + 2).Prime ∧ 167 * (167 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (167 + 2).minFac ≤ 13 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_173 : ∃ r : ℕ, 2 < r ∧ r < 173 ∧ r.Prime ∧ (r + 2).Prime ∧ 173 * (173 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (173 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_181 : ∃ r : ℕ, 2 < r ∧ r < 181 ∧ r.Prime ∧ (r + 2).Prime ∧ 181 * (181 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (181 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_193 : ∃ r : ℕ, 2 < r ∧ r < 193 ∧ r.Prime ∧ (r + 2).Prime ∧ 193 * (193 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (193 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_199 : ∃ r : ℕ, 2 < r ∧ r < 199 ∧ r.Prime ∧ (r + 2).Prime ∧ 199 * (199 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (199 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_211 : ∃ r : ℕ, 2 < r ∧ r < 211 ∧ r.Prime ∧ (r + 2).Prime ∧ 211 * (211 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (211 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_223 : ∃ r : ℕ, 2 < r ∧ r < 223 ∧ r.Prime ∧ (r + 2).Prime ∧ 223 * (223 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (223 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_229 : ∃ r : ℕ, 2 < r ∧ r < 229 ∧ r.Prime ∧ (r + 2).Prime ∧ 229 * (229 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (229 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_233 : ∃ r : ℕ, 2 < r ∧ r < 233 ∧ r.Prime ∧ (r + 2).Prime ∧ 233 * (233 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (233 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_241 : ∃ r : ℕ, 2 < r ∧ r < 241 ∧ r.Prime ∧ (r + 2).Prime ∧ 241 * (241 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (241 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_251 : ∃ r : ℕ, 2 < r ∧ r < 251 ∧ r.Prime ∧ (r + 2).Prime ∧ 251 * (251 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (251 + 2).minFac ≤ 11 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_257 : ∃ r : ℕ, 2 < r ∧ r < 257 ∧ r.Prime ∧ (r + 2).Prime ∧ 257 * (257 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (257 + 2).minFac ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_263 : ∃ r : ℕ, 2 < r ∧ r < 263 ∧ r.Prime ∧ (r + 2).Prime ∧ 263 * (263 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (263 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_271 : ∃ r : ℕ, 2 < r ∧ r < 271 ∧ r.Prime ∧ (r + 2).Prime ∧ 271 * (271 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (271 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_277 : ∃ r : ℕ, 2 < r ∧ r < 277 ∧ r.Prime ∧ (r + 2).Prime ∧ 277 * (277 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (277 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_283 : ∃ r : ℕ, 2 < r ∧ r < 283 ∧ r.Prime ∧ (r + 2).Prime ∧ 283 * (283 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (283 + 2).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨281, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_293 : ∃ r : ℕ, 2 < r ∧ r < 293 ∧ r.Prime ∧ (r + 2).Prime ∧ 293 * (293 + 2).minFac ≤ r * (r + 2) := by
  have hmf : (293 + 2).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨281, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩

private theorem block_3_32 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 32)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_7
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 9) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_13
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 15) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_19
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 21) hp
  · norm_num at hodd
  · exact case_23
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 25) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 27) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_31
  · norm_num at hodd

private theorem block_33_62 (n : ℕ) (hlo : 33 ≤ n) (hhi : n ≤ 62)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 33) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 35) hp
  · norm_num at hodd
  · exact case_37
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 39) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_43
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 45) hp
  · norm_num at hodd
  · exact case_47
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 49) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 51) hp
  · norm_num at hodd
  · exact case_53
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 55) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 57) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_61
  · norm_num at hodd

private theorem block_63_92 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 92)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 63) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 65) hp
  · norm_num at hodd
  · exact case_67
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 69) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_73
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 75) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 77) hp
  · norm_num at hodd
  · exact case_79
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 81) hp
  · norm_num at hodd
  · exact case_83
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 85) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 87) hp
  · norm_num at hodd
  · exact case_89
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 91) hp
  · norm_num at hodd

private theorem block_93_122 (n : ℕ) (hlo : 93 ≤ n) (hhi : n ≤ 122)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 93) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 95) hp
  · norm_num at hodd
  · exact case_97
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 99) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_103
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 105) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_109
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 111) hp
  · norm_num at hodd
  · exact case_113
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 115) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 117) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 119) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 121) hp
  · norm_num at hodd

private theorem block_123_152 (n : ℕ) (hlo : 123 ≤ n) (hhi : n ≤ 152)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 123) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 125) hp
  · norm_num at hodd
  · exact case_127
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 129) hp
  · norm_num at hodd
  · exact case_131
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 133) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 135) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_139
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 141) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 143) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 145) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 147) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_151
  · norm_num at hodd

private theorem block_153_182 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 182)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 153) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 155) hp
  · norm_num at hodd
  · exact case_157
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 159) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 161) hp
  · norm_num at hodd
  · exact case_163
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 165) hp
  · norm_num at hodd
  · exact case_167
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 169) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 171) hp
  · norm_num at hodd
  · exact case_173
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 175) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 177) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_181
  · norm_num at hodd

private theorem block_183_212 (n : ℕ) (hlo : 183 ≤ n) (hhi : n ≤ 212)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 183) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 185) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 187) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 189) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_193
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 195) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_199
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 201) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 203) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 205) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 207) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 209) hp
  · norm_num at hodd
  · exact case_211
  · norm_num at hodd

private theorem block_213_242 (n : ℕ) (hlo : 213 ≤ n) (hhi : n ≤ 242)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 213) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 215) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 217) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 219) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 221) hp
  · norm_num at hodd
  · exact case_223
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 225) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_229
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 231) hp
  · norm_num at hodd
  · exact case_233
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 235) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 237) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_241
  · norm_num at hodd

private theorem block_243_272 (n : ℕ) (hlo : 243 ≤ n) (hhi : n ≤ 272)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 243) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 245) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 247) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 249) hp
  · norm_num at hodd
  · exact case_251
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 253) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 255) hp
  · norm_num at hodd
  · exact case_257
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 259) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 261) hp
  · norm_num at hodd
  · exact case_263
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 265) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 267) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_271
  · norm_num at hodd

private theorem block_273_302 (n : ℕ) (hlo : 273 ≤ n) (hhi : n ≤ 302)
    (hodd : n % 2 = 1) (hp : n.Prime) (hnp : ¬ (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime 273) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 275) hp
  · norm_num at hodd
  · exact case_277
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 279) hp
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_283
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 285) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 287) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 289) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 291) hp
  · norm_num at hodd
  · exact case_293
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 295) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 297) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 299) hp
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime 301) hp
  · norm_num at hodd

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 302 → n % 2 = 1 → n.Prime → ¬ (n + 2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2)

def H2 : Prop := ∀ n : ℕ, 302 < n → n % 2 = 1 → n.Prime → ¬ (n + 2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n * (n + 2).minFac ≤ r * (r + 2)

theorem H1_holds : H1 := by
  intro n hlo hhi hodd hp hnp
  have h1 : 3 ≤ n := by omega
  rcases Nat.lt_or_ge n 33 with h33 | h33
  · exact block_3_32 n h1 (Nat.lt_succ_iff.mp h33) hodd hp hnp
  rcases Nat.lt_or_ge n 63 with h63 | h63
  · exact block_33_62 n h33 (Nat.lt_succ_iff.mp h63) hodd hp hnp
  rcases Nat.lt_or_ge n 93 with h93 | h93
  · exact block_63_92 n h63 (Nat.lt_succ_iff.mp h93) hodd hp hnp
  rcases Nat.lt_or_ge n 123 with h123 | h123
  · exact block_93_122 n h93 (Nat.lt_succ_iff.mp h123) hodd hp hnp
  rcases Nat.lt_or_ge n 153 with h153 | h153
  · exact block_123_152 n h123 (Nat.lt_succ_iff.mp h153) hodd hp hnp
  rcases Nat.lt_or_ge n 183 with h183 | h183
  · exact block_153_182 n h153 (Nat.lt_succ_iff.mp h183) hodd hp hnp
  rcases Nat.lt_or_ge n 213 with h213 | h213
  · exact block_183_212 n h183 (Nat.lt_succ_iff.mp h213) hodd hp hnp
  rcases Nat.lt_or_ge n 243 with h243 | h243
  · exact block_213_242 n h213 (Nat.lt_succ_iff.mp h243) hodd hp hnp
  rcases Nat.lt_or_ge n 273 with h273 | h273
  · exact block_243_272 n h243 (Nat.lt_succ_iff.mp h273) hodd hp hnp
  exact block_273_302 n h273 hhi hodd hp hnp

theorem main : H1 → H2 → OMA.R_oeis_a079390_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hodd hp hnp
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle hodd hp hnp
  · exact h2 n (by omega) hodd hp hnp

end OMA.R_oeis_a079390_R1_H2_R1_H1_R1
