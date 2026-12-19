import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R2.H1: 111084983 is prime, and each of the 18 numbers is written as an explicit product of primes at most 111084983.

namespace OMAHelp_e382

theorem le_of_dvd_prod (L : List ℕ) (B q : ℕ) (hq : q.Prime) (hL : ∀ x ∈ L, x.Prime ∧ x ≤ B)
    (h : q ∣ L.prod) : q ≤ B := by
  induction L with
  | nil => simp at h; exact absurd h hq.ne_one
  | cons a L ih =>
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · have ha := hL a (by simp)
      rw [(Nat.prime_dvd_prime_iff_eq hq ha.1).1 h1]; exact ha.2
    · exact ih (fun x hx => hL x (by simp [hx])) h1

end OMAHelp_e382

open OMAHelp_e382 in
theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm q hq hdq
  simp only [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
  interval_cases m
  · exact le_of_dvd_prod [2, 2, 2, 2, 2, 2, 127, 414503, 3662683] 111084983 q hq (by norm_num)
      (by rw [show ([2, 2, 2, 2, 2, 2, 127, 414503, 3662683] : List ℕ).prod = 12339873448110272 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [3, 13, 17, 53, 131, 1279, 2095943] 111084983 q hq (by norm_num)
      (by rw [show ([3, 13, 17, 53, 131, 1279, 2095943] : List ℕ).prod = 12339873448110273 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 11, 11, 478063, 106662119] 111084983 q hq (by norm_num)
      (by rw [show ([2, 11, 11, 478063, 106662119] : List ℕ).prod = 12339873448110274 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [5, 5, 101, 5483, 16843, 52919] 111084983 q hq (by norm_num)
      (by rw [show ([5, 5, 101, 5483, 16843, 52919] : List ℕ).prod = 12339873448110275 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 2, 3, 29, 4387367, 8082161] 111084983 q hq (by norm_num)
      (by rw [show ([2, 2, 3, 29, 4387367, 8082161] : List ℕ).prod = 12339873448110276 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [13451, 298799, 3070273] 111084983 q hq (by norm_num)
      (by rw [show ([13451, 298799, 3070273] : List ℕ).prod = 12339873448110277 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 7, 1451, 9377, 64781551] 111084983 q hq (by norm_num)
      (by rw [show ([2, 7, 1451, 9377, 64781551] : List ℕ).prod = 12339873448110278 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [3, 3, 31, 67, 107, 409, 15084281] 111084983 q hq (by norm_num)
      (by rw [show ([3, 3, 31, 67, 107, 409, 15084281] : List ℕ).prod = 12339873448110279 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 2, 2, 5, 23, 1549, 1559, 5554249] 111084983 q hq (by norm_num)
      (by rw [show ([2, 2, 2, 5, 23, 1549, 1559, 5554249] : List ℕ).prod = 12339873448110280 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [41, 743, 14489, 27957583] 111084983 q hq (by norm_num)
      (by rw [show ([41, 743, 14489, 27957583] : List ℕ).prod = 12339873448110281 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 3, 59, 277, 22699, 5543971] 111084983 q hq (by norm_num)
      (by rw [show ([2, 3, 59, 277, 22699, 5543971] : List ℕ).prod = 12339873448110282 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [149, 3268103, 25341289] 111084983 q hq (by norm_num)
      (by rw [show ([149, 3268103, 25341289] : List ℕ).prod = 12339873448110283 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 2, 44332831, 69586541] 111084983 q hq (by norm_num)
      (by rw [show ([2, 2, 44332831, 69586541] : List ℕ).prod = 12339873448110284 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [3, 5, 7, 11, 79, 103, 19609, 66959] 111084983 q hq (by norm_num)
      (by rw [show ([3, 5, 7, 11, 79, 103, 19609, 66959] : List ℕ).prod = 12339873448110285 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 13, 1187, 21397, 18686749] 111084983 q hq (by norm_num)
      (by rw [show ([2, 13, 1187, 21397, 18686749] : List ℕ).prod = 12339873448110286 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [599, 195127, 105576319] 111084983 q hq (by norm_num)
      (by rw [show ([599, 195127, 105576319] : List ℕ).prod = 12339873448110287 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [2, 2, 2, 2, 3, 3, 19, 97, 199, 7753, 30137] 111084983 q hq (by norm_num)
      (by rw [show ([2, 2, 2, 2, 3, 3, 19, 97, 199, 7753, 30137] : List ℕ).prod = 12339873448110288 by norm_num]; exact hdq)
  · exact le_of_dvd_prod [111084983, 111084983] 111084983 q hq (by norm_num)
      (by rw [show ([111084983, 111084983] : List ℕ).prod = 12339873448110289 by norm_num]; exact hdq)
