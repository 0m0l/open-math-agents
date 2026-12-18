import OMAStatements.S_arxiv_1907_05253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_05253.main := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨α, h1, h2, h3⟩
    by_contra hc
    have h10 : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
    have hlt : (n : ℝ) - 4 < α - 2 := by linarith
    have hsq : ((n : ℝ) - 4) ^ 2 < (α - 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
    nlinarith
  · intro h9
    refine ⟨(n : ℝ) - 2 + 1 / 100, by linarith, by linarith, ?_⟩
    interval_cases n <;> norm_num
  · rintro ⟨α, h1, h2, h3⟩
    have hc : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
    rcases hc with rfl | rfl | rfl | h5
    · exfalso
      norm_num at h1 h2 h3
      nlinarith
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have h5' : (5 : ℝ) ≤ n := by exact_mod_cast h5
      have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [div_lt_div_iff₀ (by norm_num) hpos] at h3
      have ha : 1 < (α - 2) ^ 2 := by nlinarith
      have hb : ((n : ℝ) - 1 - α) ^ 2 < 1 := by nlinarith
      nlinarith
  · rintro (rfl | rfl)
    · exact ⟨3 / 2, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨21 / 10, by norm_num, by norm_num, by norm_num⟩
