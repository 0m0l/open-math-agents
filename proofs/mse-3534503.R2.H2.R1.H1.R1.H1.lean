import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H1

lemma len_cases {r P : ℕ} (hr : r.Prime) (h2 : 2 < r) (hP : r < P) (h13 : P ≤ 13) :
    r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
  have hr13 : r < 13 := by omega
  interval_cases r <;> first | omega | (norm_num at hr)

lemma base_cases {p P : ℕ} (hp : p.Prime) (h2 : 2 < p) (hP : p ≤ P) (h13 : P ≤ 13) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have hp13 : p ≤ 13 := by omega
  interval_cases p <;> first | omega | (norm_num at hp)

/-- Every sum in a base other than `3` has a prime factor above `13`. -/
lemma big_factor {p r : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hr : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ 13 < q := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12207031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5229043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩

/-- Every sum in base `3` has a prime factor other than `3`. -/
lemma three_factor {r : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, 3^i) ∧ q ≠ 3 := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H1

open OMA.P_mse_3534503_R2_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1.H1 := by
  intro P hP h13 S hS hSp
  by_cases hex : ∃ p ∈ S, p ≠ 3
  · obtain ⟨p, hpS, hp3⟩ := hex
    obtain ⟨hpp, hp2, hpP⟩ := hSp p hpS
    have hb : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      rcases base_cases hpp hp2 hpP h13 with h | h | h | h | h
      · exact absurd h hp3
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨p, hpS, fun r hr hr2 hrP => ?_⟩
    obtain ⟨q, hq, hqd, hq13⟩ := big_factor hb (len_cases hr hr2 hrP h13)
    exact ⟨q, hq, hqd, Or.inl (by omega)⟩
  · push Not at hex
    obtain ⟨p, hpS⟩ := hS
    have hp3 : p = 3 := hex p hpS
    subst hp3
    refine ⟨3, hpS, fun r hr hr2 hrP => ?_⟩
    obtain ⟨q, hq, hqd, hq3⟩ := three_factor (len_cases hr hr2 hrP h13)
    exact ⟨q, hq, hqd, Or.inr (fun hqS => hq3 (hex q hqS))⟩
