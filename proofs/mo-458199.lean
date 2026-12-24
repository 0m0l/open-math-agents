import OMAStatements.S_mo_458199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458199.main := by
  intro n p q hn hp hq
  have hn1 : 0 < n - 1 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have key : (n + 1) / (n - 1) * (p / (p - 1)) ≤ q ↔
      (n - 1) * (1 / p) ≤ (n - 1) + -(n + 1) * (1 / q) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hn1 hp1)]
    have e : (n - 1) + -(n + 1) * (1 / q) - (n - 1) * (1 / p)
        = (q * ((n - 1) * (p - 1)) - (n + 1) * p) / (p * q) := by
      field_simp
      ring
    rw [← sub_nonneg, ← sub_nonneg (b := (n - 1) * (1 / p)), e]
    constructor
    · intro h
      exact div_nonneg h (mul_pos hp0 hq).le
    · intro h
      by_contra h'
      exact absurd h (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp h') (mul_pos hp0 hq)))
  rw [key]
  have r1 : ∀ δ : ℝ, 0 < δ → δ ^ (n - 1) * (δ ^ (-(n + 1))) ^ (1 / q)
      = δ ^ ((n - 1) + -(n + 1) * (1 / q)) := by
    intro δ h
    rw [← Real.rpow_mul h.le, ← Real.rpow_add h]
  have r2 : ∀ δ : ℝ, 0 < δ → (δ ^ (n - 1)) ^ (1 / p) = δ ^ ((n - 1) * (1 / p)) := by
    intro δ h
    rw [← Real.rpow_mul h.le]
  generalize (n - 1) + -(n + 1) * (1 / q) = a at *
  generalize (n - 1) * (1 / p) = b at *
  constructor
  · rintro ⟨C, hC, h⟩
    by_contra hab
    have hd : 0 < b - a := by linarith [not_le.mp hab]
    have hC1 : 0 < C + 1 := by linarith
    have hδ : 0 < (C + 1) ^ (-(1 / (b - a))) := Real.rpow_pos_of_pos hC1 _
    have hδ1 : (C + 1) ^ (-(1 / (b - a))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr (by positivity))
    have h2 := h _ hδ hδ1
    have h3 : ((C + 1) ^ (-(1 / (b - a)))) ^ (a - b) = C + 1 := by
      rw [← Real.rpow_mul hC1.le]
      have : -(1 / (b - a)) * (a - b) = 1 := by
        have := hd.ne'
        field_simp
        ring
      rw [this, Real.rpow_one]
    rw [r1 _ hδ, r2 _ hδ] at h2
    generalize (C + 1) ^ (-(1 / (b - a))) = δ at *
    have h4 : δ ^ a = (C + 1) * δ ^ b := by
      rw [← h3, ← Real.rpow_add hδ]
      congr 1
      ring
    have h5 : 0 < δ ^ b := Real.rpow_pos_of_pos hδ _
    rw [h4] at h2
    nlinarith
  · intro hab
    refine ⟨1, one_pos, fun δ h0 h1 => ?_⟩
    rw [r1 δ h0, r2 δ h0, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hab
