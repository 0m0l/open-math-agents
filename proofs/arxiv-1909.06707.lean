import OMAStatements.S_arxiv_1909_06707
import Mathlib

namespace OMA.P_arxiv_1909_06707
open OMA.S_arxiv_1909_06707

theorem v2 (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl
theorem v3 (x : Fin 3 → ℝ) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

theorem motz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1 + a ^ 2 * b + a * b ^ 2 - 3 * a * b = 0) : a = 1 ∧ b = 1 := by
  have hp0 : 0 ≤ a * b := mul_nonneg ha hb
  have hs0 : 0 ≤ a + b := by linarith
  have hs : (a + b) ^ 2 ≥ 4 * (a * b) := by nlinarith [sq_nonneg (a - b)]
  have hsp : (a * b) * (a + b) = 3 * (a * b) - 1 := by linear_combination h
  have hp : 0 < a * b := by
    rcases hp0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hsp; linarith
  have key : ((a * b) - 1) ^ 2 * (4 * (a * b) - 1) ≤ 0 := by
    have h2 : ((a * b) * (a + b)) ^ 2 ≥ (a * b) ^ 2 * (4 * (a * b)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    rw [hsp] at h2
    nlinarith [h2]
  have p1 : a * b = 1 := by
    by_contra hne
    have hpos : 0 < ((a * b) - 1) ^ 2 := by
      have : (a * b) - 1 ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have h4 : 4 * (a * b) - 1 ≤ 0 := by
      by_contra h5; push Not at h5
      have := mul_pos hpos h5; linarith
    have : (a * b) * (a + b) ≥ 0 := mul_nonneg hp0 hs0
    linarith
  have s2 : a + b = 2 := by
    rw [p1] at hsp; linarith
  have hab : (a - b) ^ 2 = 0 := by nlinarith
  have : a = b := by nlinarith [sq_nonneg (a - b)]
  constructor <;> nlinarith

theorem motzH (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : C ^ 3 + A ^ 2 * B + A * B ^ 2 - 3 * A * B * C = 0) :
    (C = 0 ∧ (A = 0 ∨ B = 0)) ∨ (A = C ∧ B = C ∧ 0 < C) := by
  rcases hC.lt_or_eq with hC0 | hC0
  · right
    have h1 : 1 + (A / C) ^ 2 * (B / C) + (A / C) * (B / C) ^ 2 - 3 * (A / C) * (B / C) = 0 := by
      have hc3 : C ^ 3 ≠ 0 := by positivity
      field_simp
      linear_combination h
    obtain ⟨ha, hb⟩ := motz (A / C) (B / C) (div_nonneg hA hC) (div_nonneg hB hC) h1
    rw [div_eq_one_iff_eq hC0.ne'] at ha hb
    exact ⟨ha, hb, hC0⟩
  · left
    subst hC0
    refine ⟨rfl, ?_⟩
    have : A * B * (A + B) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h2 | h2
    · exact mul_eq_zero.mp h2
    · left; linarith

theorem s2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqcases (u v : ℝ) (h : u ^ 2 = v ^ 2) : u = v ∨ u = -v :=
  mul_self_eq_mul_self_iff.mp (by nlinarith)

theorem part1 : {x | f1 x = 0} = {![1 / Real.sqrt 2, 1 / Real.sqrt 2], ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]} := by
  have hs := s2
  set s := 1 / Real.sqrt 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f1]
  constructor
  · intro h
    have e1 : (x 0 ^ 2 - x 1 ^ 2) ^ 2 + 2 * (x 0 * x 1 - 1 / 2) ^ 2 = 0 := by linear_combination h
    have ha : x 0 ^ 2 - x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 * x 1 - 1 / 2)]
    have hb : x 0 * x 1 = 1 / 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 * x 1 - 1 / 2)]
    have h4 : (x 0 ^ 2) ^ 2 = (1 / 2) ^ 2 := by nlinarith
    have hx0 : x 0 ^ 2 = 1 / 2 := by
      have hn : 0 ≤ x 0 ^ 2 := sq_nonneg _
      rcases sqcases _ _ h4 with h5 | h5
      · exact h5
      · linarith
    have heq : x 1 = x 0 := by nlinarith [sq_nonneg (x 0 - x 1)]
    rw [v2 x, heq]
    rcases sqcases (x 0) s (by rw [hx0, hs]) with h6 | h6
    · left; rw [h6]
    · right; rw [h6]
  · rintro (h | h) <;> rw [h] <;> simp <;> nlinarith [hs]

theorem part2 : {x | x ≠ 0 ∧ g1 x = 0} =
    cone {![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2], ![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]} := by
  have hs := s2
  set s := 1 / Real.sqrt 2
  ext x
  simp only [Set.mem_ofPred_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g1]
  constructor
  · rintro ⟨hx, h⟩
    have e1 : (x 1 ^ 2 - x 2 ^ 2) ^ 2 + 2 * (x 1 * x 2 - x 0 ^ 2 / 2) ^ 2 = 0 := by linear_combination h
    have ha : x 1 ^ 2 - x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 1 * x 2 - x 0 ^ 2 / 2)]
    have hb : x 1 * x 2 = x 0 ^ 2 / 2 := by nlinarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 1 * x 2 - x 0 ^ 2 / 2)]
    have h4 : (x 1 ^ 2) ^ 2 = (x 0 ^ 2 / 2) ^ 2 := by nlinarith
    have hx1 : x 1 ^ 2 = x 0 ^ 2 / 2 := by
      rcases sqcases _ _ h4 with h5 | h5
      · exact h5
      · nlinarith [sq_nonneg (x 1), sq_nonneg (x 0)]
    have heq : x 2 = x 1 := by nlinarith [sq_nonneg (x 1 - x 2)]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      rw [v3 x, heq]
      have : x 1 = 0 := by rw [h0] at hx1; nlinarith
      rw [h0, this]; funext i; fin_cases i <;> simp
    refine ⟨x 0, hx0, ?_⟩
    rcases sqcases (x 1) (x 0 * s) (by rw [hx1, mul_pow, hs]; ring) with h6 | h6
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [v3 x, heq, h6]; funext i; fin_cases i <;> simp
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [v3 x, heq, h6]; funext i; fin_cases i <;> simp
  · rintro ⟨t, ht, p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      rcases hp with rfl | rfl <;> simp at this <;> exact ht this
    · rcases hp with rfl | rfl <;> simp <;> linear_combination (2 * t ^ 4 * (s ^ 2 - 1 / 2)) * hs

theorem part3 : {x | f2 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f2]
  constructor
  · intro h
    set a := x 0 ^ 2 with ha
    set b := x 1 ^ 2 with hb
    have ha0 : 0 ≤ a := sq_nonneg _
    have hb0 : 0 ≤ b := sq_nonneg _
    have e : a * (b - 1) ^ 2 / 2 + (a - 1) ^ 2 * (a + 2) / 6 = 0 := by
      rw [ha, hb]; linear_combination h
    have t1 : 0 ≤ a * (b - 1) ^ 2 / 2 := by positivity
    have t2 : 0 ≤ (a - 1) ^ 2 * (a + 2) / 6 := by positivity
    have e2 : (a - 1) ^ 2 * (a + 2) = 0 := by linarith
    have a1 : a = 1 := by
      rcases mul_eq_zero.mp e2 with h3 | h3
      · nlinarith [sq_nonneg (a - 1)]
      · linarith
    have e1 : a * (b - 1) ^ 2 = 0 := by linarith
    rw [a1, one_mul] at e1
    have b1 : b = 1 := by nlinarith [sq_nonneg (b - 1)]
    rcases sqcases (x 0) 1 (by rw [← ha, a1]; norm_num) with h0 | h0 <;>
    rcases sqcases (x 1) 1 (by rw [← hb, b1]; norm_num) with h1 | h1 <;>
    · rw [v2 x, h0, h1]; simp
  · rintro (h | h | h | h) <;> rw [h] <;> simp <;> norm_num

theorem part4 : {x | x ≠ 0 ∧ g2 x = 0} =
    cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 0, 1]} := by
  ext x
  simp only [Set.mem_ofPred_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g2]
  constructor
  · rintro ⟨hx, h⟩
    set A := x 1 ^ 2 with hA
    set B := x 2 ^ 2 with hB
    set C := x 0 ^ 2 with hC
    have hA0 : 0 ≤ A := sq_nonneg _
    have hB0 : 0 ≤ B := sq_nonneg _
    have hC0 : 0 ≤ C := sq_nonneg _
    have e : A * (B - C) ^ 2 / 2 + (A - C) ^ 2 * (A + 2 * C) / 6 = 0 := by
      rw [hA, hB, hC]; linear_combination h
    have t1 : 0 ≤ A * (B - C) ^ 2 / 2 := by positivity
    have t2 : 0 ≤ (A - C) ^ 2 * (A + 2 * C) / 6 := by positivity
    have e2 : (A - C) ^ 2 * (A + 2 * C) = 0 := by linarith
    have e1 : A * (B - C) ^ 2 = 0 := by linarith
    have hAC : A = C := by
      rcases mul_eq_zero.mp e2 with h3 | h3
      · nlinarith [sq_nonneg (A - C)]
      · linarith
    rcases hC0.lt_or_eq with hCp | hCz
    · have hBC : B = C := by
        rw [hAC] at e1
        rcases mul_eq_zero.mp e1 with h3 | h3
        · linarith
        · nlinarith [sq_nonneg (B - C)]
      have hx0 : x 0 ≠ 0 := by intro h0; rw [hC, h0] at hCp; simp at hCp
      refine ⟨x 0, hx0, ?_⟩
      rcases sqcases (x 1) (x 0) (by rw [← hA, ← hC, hAC]) with h1 | h1 <;>
      rcases sqcases (x 2) (x 0) (by rw [← hB, ← hC, hBC]) with h2 | h2
      · exact ⟨_, Or.inl rfl, by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
    · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
      have hx2 : x 2 ≠ 0 := by
        intro h2; apply hx; rw [v3 x, h0, h1, h2]; funext i; fin_cases i <;> simp
      refine ⟨x 2, hx2, _, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      rw [v3 x, h0, h1]; funext i; fin_cases i <;> simp
  · rintro ⟨t, ht, p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (have := congrFun h0 0; simp at this; exact ht this)
        | (have := congrFun h0 2; simp at this; exact ht this)
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem part5 : {x | f3 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f3]
  constructor
  · intro h
    obtain ⟨a1, b1⟩ := motz (x 0 ^ 2) (x 1 ^ 2) (sq_nonneg _) (sq_nonneg _)
      (by linear_combination h)
    rcases sqcases (x 0) 1 (by rw [a1]; norm_num) with h0 | h0 <;>
    rcases sqcases (x 1) 1 (by rw [b1]; norm_num) with h1 | h1 <;>
    · rw [v2 x, h0, h1]; simp
  · rintro (h | h | h | h) <;> rw [h] <;> simp <;> norm_num

theorem part6 : {x | x ≠ 0 ∧ g3 x = 0} =
    cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 1, 0], ![0, 0, 1]} := by
  ext x
  simp only [Set.mem_ofPred_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff, g3]
  constructor
  · rintro ⟨hx, h⟩
    rcases motzH (x 1 ^ 2) (x 2 ^ 2) (x 0 ^ 2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linear_combination h) with ⟨hC, hAB⟩ | ⟨hAC, hBC, hCp⟩
    · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      rcases hAB with hA | hB
      · have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
        have hx2 : x 2 ≠ 0 := by
          intro h2; apply hx; rw [v3 x, h0, h1, h2]; funext i; fin_cases i <;> simp
        refine ⟨x 2, hx2, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
        rw [v3 x, h0, h1]; funext i; fin_cases i <;> simp
      · have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
        have hx1 : x 1 ≠ 0 := by
          intro h1; apply hx; rw [v3 x, h0, h1, h2]; funext i; fin_cases i <;> simp
        refine ⟨x 1, hx1, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
        rw [v3 x, h0, h2]; funext i; fin_cases i <;> simp
    · have hx0 : x 0 ≠ 0 := by intro h0; rw [h0] at hCp; simp at hCp
      refine ⟨x 0, hx0, ?_⟩
      rcases sqcases (x 1) (x 0) hAC with h1 | h1 <;>
      rcases sqcases (x 2) (x 0) hBC with h2 | h2
      · exact ⟨_, Or.inl rfl, by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [v3 x, h1, h2]; funext i; fin_cases i <;> simp⟩
  · rintro ⟨t, ht, p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (have := congrFun h0 0; simp at this; exact ht this)
        | (have := congrFun h0 1; simp at this; exact ht this)
        | (have := congrFun h0 2; simp at this; exact ht this)
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

end OMA.P_arxiv_1909_06707

open OMA.P_arxiv_1909_06707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707.main :=
  ⟨⟨part1, part2⟩, ⟨part3, part4⟩, ⟨part5, part6⟩⟩
