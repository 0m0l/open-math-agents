import OMAStatements.S_mo_458199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458199.main := by
  intro n p q hn hp hq
  have hn' : 0 < n - 1 := by linarith
  have hp' : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (n - 1) + (-(n + 1)) * (1 / q) - (n - 1) * (1 / p) := ⟨_, rfl⟩
  have hfac : e = (n - 1) * (p - 1) / (p * q) * (q - (n + 1) / (n - 1) * (p / (p - 1))) := by
    rw [he]
    field_simp
    ring
  have hpos : 0 < (n - 1) * (p - 1) / (p * q) := by positivity
  have key : ∀ δ : ℝ, 0 < δ → δ ^ (n - 1) * (δ ^ (-(n + 1))) ^ (1 / q)
      = δ ^ e * (δ ^ (n - 1)) ^ (1 / p) := by
    intro δ hδ
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ, he]
    congr 1
    ring
  constructor
  · rintro ⟨C, hC, h⟩
    by_contra hlt
    push Not at hlt
    have hneg : e < 0 := by
      rw [hfac]
      exact mul_neg_of_pos_of_neg hpos (by linarith)
    have h0 : 0 < (C + 1) ^ (1 / e) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : (C + 1) ^ (1 / e) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (one_div_neg.mpr hneg)
    have h2 := h _ h0 h1
    rw [key _ h0] at h2
    have h3 := le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h0 _) _)
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hneg.ne, Real.rpow_one] at h3
    linarith
  · intro hle
    refine ⟨1, one_pos, fun δ h0 h1 => ?_⟩
    rw [key δ h0]
    have he0 : 0 ≤ e := by
      rw [hfac]
      exact mul_nonneg hpos.le (by linarith)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_one h0.le h1.le he0)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h0 _) _).le
