import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2
import Mathlib

lemma aux382 (L : List ℕ) (B : ℕ) (hpos : ∀ a ∈ L, 0 < a) (h : ∀ a ∈ L, a ≤ B) (q : ℕ)
    (hq : q.Prime) (hd : q ∣ L.prod) : q ≤ B := by
  induction L with
  | nil =>
    simp at hd
    exact absurd hd hq.one_lt.ne'
  | cons a L ih =>
    rw [List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
    · exact le_trans (Nat.le_of_dvd (hpos a (by simp)) h1) (h a (by simp))
    · exact ih (fun b hb => hpos b (by simp [hb])) (fun b hb => h b (by simp [hb])) h1

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm q hq hd
  rw [Finset.mem_Icc] at hm
  obtain ⟨k, rfl⟩ : ∃ k, m = 12339873448110272 + k := ⟨m - 12339873448110272, by omega⟩
  have hk : k ≤ 17 := by omega
  interval_cases k
  · norm_num at hd
    have e : ([2, 2, 2, 2, 2, 2, 127, 414503, 3662683] : List ℕ).prod = 12339873448110272 := by norm_num
    exact aux382 [2, 2, 2, 2, 2, 2, 127, 414503, 3662683] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([3, 13, 17, 53, 131, 1279, 2095943] : List ℕ).prod = 12339873448110273 := by norm_num
    exact aux382 [3, 13, 17, 53, 131, 1279, 2095943] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 11, 11, 478063, 106662119] : List ℕ).prod = 12339873448110274 := by norm_num
    exact aux382 [2, 11, 11, 478063, 106662119] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([5, 5, 101, 5483, 16843, 52919] : List ℕ).prod = 12339873448110275 := by norm_num
    exact aux382 [5, 5, 101, 5483, 16843, 52919] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 2, 3, 29, 4387367, 8082161] : List ℕ).prod = 12339873448110276 := by norm_num
    exact aux382 [2, 2, 3, 29, 4387367, 8082161] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([13451, 298799, 3070273] : List ℕ).prod = 12339873448110277 := by norm_num
    exact aux382 [13451, 298799, 3070273] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 7, 1451, 9377, 64781551] : List ℕ).prod = 12339873448110278 := by norm_num
    exact aux382 [2, 7, 1451, 9377, 64781551] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([3, 3, 31, 67, 107, 409, 15084281] : List ℕ).prod = 12339873448110279 := by norm_num
    exact aux382 [3, 3, 31, 67, 107, 409, 15084281] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 2, 2, 5, 23, 1549, 1559, 5554249] : List ℕ).prod = 12339873448110280 := by norm_num
    exact aux382 [2, 2, 2, 5, 23, 1549, 1559, 5554249] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([41, 743, 14489, 27957583] : List ℕ).prod = 12339873448110281 := by norm_num
    exact aux382 [41, 743, 14489, 27957583] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 3, 59, 277, 22699, 5543971] : List ℕ).prod = 12339873448110282 := by norm_num
    exact aux382 [2, 3, 59, 277, 22699, 5543971] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([149, 3268103, 25341289] : List ℕ).prod = 12339873448110283 := by norm_num
    exact aux382 [149, 3268103, 25341289] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 2, 44332831, 69586541] : List ℕ).prod = 12339873448110284 := by norm_num
    exact aux382 [2, 2, 44332831, 69586541] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([3, 5, 7, 11, 79, 103, 19609, 66959] : List ℕ).prod = 12339873448110285 := by norm_num
    exact aux382 [3, 5, 7, 11, 79, 103, 19609, 66959] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 13, 1187, 21397, 18686749] : List ℕ).prod = 12339873448110286 := by norm_num
    exact aux382 [2, 13, 1187, 21397, 18686749] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([599, 195127, 105576319] : List ℕ).prod = 12339873448110287 := by norm_num
    exact aux382 [599, 195127, 105576319] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([2, 2, 2, 2, 3, 3, 19, 97, 199, 7753, 30137] : List ℕ).prod = 12339873448110288 := by norm_num
    exact aux382 [2, 2, 2, 2, 3, 3, 19, 97, 199, 7753, 30137] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
  · norm_num at hd
    have e : ([111084983, 111084983] : List ℕ).prod = 12339873448110289 := by norm_num
    exact aux382 [111084983, 111084983] 111084983 (by norm_num) (by norm_num) q hq (by rw [e]; exact hd)
