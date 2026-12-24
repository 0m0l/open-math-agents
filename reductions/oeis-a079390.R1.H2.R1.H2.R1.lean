import OMAReductions.R_oeis_a079390_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a079390.R1.H2.R1 at n = 302 (41 composite/prime cases in [3, 302]). -/

namespace OMA.R_oeis_a079390_R1_H2_R1_H2_R1

private theorem case_9 : ∃ r : ℕ, 2 < r ∧ r < 9 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 9 * (9 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_15 : ∃ r : ℕ, 2 < r ∧ r < 15 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 15 * (15 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 15 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_21 : ∃ r : ℕ, 2 < r ∧ r < 21 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 21 * (21 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 21 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_27 : ∃ r : ℕ, 2 < r ∧ r < 27 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 27 * (27 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 27 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_35 : ∃ r : ℕ, 2 < r ∧ r < 35 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 35 * (35 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 35 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_39 : ∃ r : ℕ, 2 < r ∧ r < 39 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 39 * (39 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 39 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_45 : ∃ r : ℕ, 2 < r ∧ r < 45 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 45 * (45 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 45 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_51 : ∃ r : ℕ, 2 < r ∧ r < 51 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 51 * (51 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 51 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_57 : ∃ r : ℕ, 2 < r ∧ r < 57 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 57 * (57 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 57 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_65 : ∃ r : ℕ, 2 < r ∧ r < 65 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 65 * (65 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 65 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_69 : ∃ r : ℕ, 2 < r ∧ r < 69 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 69 * (69 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 69 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨59, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_77 : ∃ r : ℕ, 2 < r ∧ r < 77 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 77 * (77 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 77 ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_81 : ∃ r : ℕ, 2 < r ∧ r < 81 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 81 * (81 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 81 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_87 : ∃ r : ℕ, 2 < r ∧ r < 87 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 87 * (87 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 87 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_95 : ∃ r : ℕ, 2 < r ∧ r < 95 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 95 * (95 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 95 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_99 : ∃ r : ℕ, 2 < r ∧ r < 99 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 99 * (99 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 99 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_105 : ∃ r : ℕ, 2 < r ∧ r < 105 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 105 * (105 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 105 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨101, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_111 : ∃ r : ℕ, 2 < r ∧ r < 111 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 111 * (111 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 111 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_125 : ∃ r : ℕ, 2 < r ∧ r < 125 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 125 * (125 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 125 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_129 : ∃ r : ℕ, 2 < r ∧ r < 129 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 129 * (129 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 129 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_135 : ∃ r : ℕ, 2 < r ∧ r < 135 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 135 * (135 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 135 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨107, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_147 : ∃ r : ℕ, 2 < r ∧ r < 147 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 147 * (147 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 147 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_155 : ∃ r : ℕ, 2 < r ∧ r < 155 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 155 * (155 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 155 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_161 : ∃ r : ℕ, 2 < r ∧ r < 161 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 161 * (161 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 161 ≤ 7 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_165 : ∃ r : ℕ, 2 < r ∧ r < 165 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 165 * (165 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 165 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_171 : ∃ r : ℕ, 2 < r ∧ r < 171 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 171 * (171 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 171 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_177 : ∃ r : ℕ, 2 < r ∧ r < 177 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 177 * (177 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 177 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨149, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_189 : ∃ r : ℕ, 2 < r ∧ r < 189 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 189 * (189 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 189 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨179, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_195 : ∃ r : ℕ, 2 < r ∧ r < 195 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 195 * (195 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 195 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_209 : ∃ r : ℕ, 2 < r ∧ r < 209 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 209 * (209 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 209 ≤ 11 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_221 : ∃ r : ℕ, 2 < r ∧ r < 221 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 221 * (221 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 221 ≤ 13 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_225 : ∃ r : ℕ, 2 < r ∧ r < 225 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 225 * (225 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 225 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_231 : ∃ r : ℕ, 2 < r ∧ r < 231 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 231 * (231 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 231 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_237 : ∃ r : ℕ, 2 < r ∧ r < 237 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 237 * (237 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 237 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_249 : ∃ r : ℕ, 2 < r ∧ r < 249 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 249 * (249 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 249 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_255 : ∃ r : ℕ, 2 < r ∧ r < 255 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 255 * (255 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 255 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_261 : ∃ r : ℕ, 2 < r ∧ r < 261 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 261 * (261 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 261 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_267 : ∃ r : ℕ, 2 < r ∧ r < 267 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 267 * (267 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 267 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨239, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_275 : ∃ r : ℕ, 2 < r ∧ r < 275 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 275 * (275 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 275 ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_279 : ∃ r : ℕ, 2 < r ∧ r < 279 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 279 * (279 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 279 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩
private theorem case_291 : ∃ r : ℕ, 2 < r ∧ r < 291 ∧ r.Prime ∧ (r + 2).Prime ∧ Nat.minFac 291 * (291 + 2) ≤ r * (r + 2) := by
  have hmf : Nat.minFac 291 ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by norm_num)
  exact ⟨281, by norm_num, by norm_num, by norm_num, by norm_num, by nlinarith⟩

private theorem block_3_32 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 32)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_9
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_15
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_21
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (25 + 2)) hp2
  · norm_num at hodd
  · exact case_27
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_33_62 (n : ℕ) (hlo : 33 ≤ n) (hhi : n ≤ 62)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (33 + 2)) hp2
  · norm_num at hodd
  · exact case_35
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_39
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_45
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (49 + 2)) hp2
  · norm_num at hodd
  · exact case_51
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (55 + 2)) hp2
  · norm_num at hodd
  · exact case_57
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_63_92 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 92)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (63 + 2)) hp2
  · norm_num at hodd
  · exact case_65
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_69
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (75 + 2)) hp2
  · norm_num at hodd
  · exact case_77
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_81
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (85 + 2)) hp2
  · norm_num at hodd
  · exact case_87
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (91 + 2)) hp2
  · norm_num at hodd

private theorem block_93_122 (n : ℕ) (hlo : 93 ≤ n) (hhi : n ≤ 122)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (93 + 2)) hp2
  · norm_num at hodd
  · exact case_95
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_99
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_105
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_111
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (115 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (117 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (119 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (121 + 2)) hp2
  · norm_num at hodd

private theorem block_123_152 (n : ℕ) (hlo : 123 ≤ n) (hhi : n ≤ 152)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (123 + 2)) hp2
  · norm_num at hodd
  · exact case_125
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_129
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (133 + 2)) hp2
  · norm_num at hodd
  · exact case_135
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (141 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (143 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (145 + 2)) hp2
  · norm_num at hodd
  · exact case_147
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_153_182 (n : ℕ) (hlo : 153 ≤ n) (hhi : n ≤ 182)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (153 + 2)) hp2
  · norm_num at hodd
  · exact case_155
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (159 + 2)) hp2
  · norm_num at hodd
  · exact case_161
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_165
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (169 + 2)) hp2
  · norm_num at hodd
  · exact case_171
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (175 + 2)) hp2
  · norm_num at hodd
  · exact case_177
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_183_212 (n : ℕ) (hlo : 183 ≤ n) (hhi : n ≤ 212)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (183 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (185 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (187 + 2)) hp2
  · norm_num at hodd
  · exact case_189
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_195
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (201 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (203 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (205 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (207 + 2)) hp2
  · norm_num at hodd
  · exact case_209
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_213_242 (n : ℕ) (hlo : 213 ≤ n) (hhi : n ≤ 242)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (213 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (215 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (217 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (219 + 2)) hp2
  · norm_num at hodd
  · exact case_221
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_225
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_231
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (235 + 2)) hp2
  · norm_num at hodd
  · exact case_237
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_243_272 (n : ℕ) (hlo : 243 ≤ n) (hhi : n ≤ 272)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (243 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (245 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (247 + 2)) hp2
  · norm_num at hodd
  · exact case_249
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (253 + 2)) hp2
  · norm_num at hodd
  · exact case_255
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (259 + 2)) hp2
  · norm_num at hodd
  · exact case_261
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (265 + 2)) hp2
  · norm_num at hodd
  · exact case_267
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd

private theorem block_273_302 (n : ℕ) (hlo : 273 ≤ n) (hhi : n ≤ 302)
    (hodd : n % 2 = 1) (hnp : ¬ n.Prime) (hp2 : (n + 2).Prime) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2) := by
  interval_cases n
  · exfalso; exact (by norm_num : ¬ Nat.Prime (273 + 2)) hp2
  · norm_num at hodd
  · exact case_275
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exact case_279
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (285 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (287 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (289 + 2)) hp2
  · norm_num at hodd
  · exact case_291
  · norm_num at hodd
  · exfalso; exact hnp (by norm_num)
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (295 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (297 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (299 + 2)) hp2
  · norm_num at hodd
  · exfalso; exact (by norm_num : ¬ Nat.Prime (301 + 2)) hp2
  · norm_num at hodd

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 302 → n % 2 = 1 → ¬ n.Prime → (n + 2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2)

def H2 : Prop := ∀ n : ℕ, 302 < n → n % 2 = 1 → ¬ n.Prime → (n + 2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r + 2).Prime ∧ n.minFac * (n + 2) ≤ r * (r + 2)

theorem H1_holds : H1 := by
  intro n hlo hhi hodd hnp hp2
  have h1 : 3 ≤ n := by omega
  rcases Nat.lt_or_ge n 33 with h33 | h33
  · exact block_3_32 n h1 (Nat.lt_succ_iff.mp h33) hodd hnp hp2
  rcases Nat.lt_or_ge n 63 with h63 | h63
  · exact block_33_62 n h33 (Nat.lt_succ_iff.mp h63) hodd hnp hp2
  rcases Nat.lt_or_ge n 93 with h93 | h93
  · exact block_63_92 n h63 (Nat.lt_succ_iff.mp h93) hodd hnp hp2
  rcases Nat.lt_or_ge n 123 with h123 | h123
  · exact block_93_122 n h93 (Nat.lt_succ_iff.mp h123) hodd hnp hp2
  rcases Nat.lt_or_ge n 153 with h153 | h153
  · exact block_123_152 n h123 (Nat.lt_succ_iff.mp h153) hodd hnp hp2
  rcases Nat.lt_or_ge n 183 with h183 | h183
  · exact block_153_182 n h153 (Nat.lt_succ_iff.mp h183) hodd hnp hp2
  rcases Nat.lt_or_ge n 213 with h213 | h213
  · exact block_183_212 n h183 (Nat.lt_succ_iff.mp h213) hodd hnp hp2
  rcases Nat.lt_or_ge n 243 with h243 | h243
  · exact block_213_242 n h213 (Nat.lt_succ_iff.mp h243) hodd hnp hp2
  rcases Nat.lt_or_ge n 273 with h273 | h273
  · exact block_243_272 n h243 (Nat.lt_succ_iff.mp h273) hodd hnp hp2
  exact block_273_302 n h273 hhi hodd hnp hp2

theorem main : H1 → H2 → OMA.R_oeis_a079390_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hodd hnp hp2
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle hodd hnp hp2
  · exact h2 n (by omega) hodd hnp hp2

end OMA.R_oeis_a079390_R1_H2_R1_H2_R1
