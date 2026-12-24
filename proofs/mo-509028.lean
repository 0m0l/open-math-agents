import OMAStatements.S_mo_509028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dF dQ rF rQ hF hQ μF μE μQ
    have a : (0:ℚ) < rF := by exact_mod_cast hF
    have b : (0:ℚ) < rQ := by exact_mod_cast hQ
    have c : (0:ℚ) < ((rF + rQ : ℕ) : ℚ) := by push_cast; linarith
    simp only [μF, μE, μQ]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ a c, div_le_div_iff₀ c b]; push_cast
      constructor <;> intro h <;> nlinarith
    · rw [div_lt_div_iff₀ a c, div_lt_div_iff₀ c b]; push_cast
      constructor <;> intro h <;> nlinarith
    · rw [div_eq_div_iff a.ne' c.ne', div_eq_div_iff c.ne' b.ne']; push_cast
      constructor <;> intro h <;> linear_combination h
  · intro d r _
    refine ⟨neg_div _ _, fun h => by simp [h]⟩
  · intro ι s deg rk μ0 hs hr hd
    have h : (0:ℚ) < ∑ i ∈ s, (rk i : ℚ) :=
      Finset.sum_pos (fun i hi => by exact_mod_cast hr i hi) hs
    rw [Finset.sum_congr rfl hd, ← Finset.mul_sum, mul_div_assoc, div_self h.ne', mul_one]
  · intro dF dQ rF rQ hF hQ h0 h
    have a : (0:ℚ) < rF := by exact_mod_cast hF
    have b : (0:ℚ) < rQ := by exact_mod_cast hQ
    have : 0 < dF := by
      have := mul_pos h a
      rwa [div_mul_cancel₀ _ a.ne'] at this
    have hq : dQ < 0 := by linarith
    exact ⟨hq, div_neg_of_neg_of_pos hq b⟩
