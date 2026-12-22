import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq hqQ h3 h4
  by_contra hcon
  rw [ge_iff_le, not_le] at hcon
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 / Q^2 := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  have hqS : (q:ℝ)^2 * S ≤ 1 := by
    rw [hS, mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hqpos.le hqQ 2
  have hc : |((u : ℝ) * α + (v : ℝ) * β + γ) / β| < S := by
    rw [abs_div, div_lt_iff₀ hβpos]
    calc |(u : ℝ) * α + (v : ℝ) * β + γ| < |β| / Q^2 := hcon
      _ = S * |β| := by rw [hS]; ring
  have h1' : |θ₁ - α / β| < S / 100 := by
    have : 1 / (100 * Q^2) = S/100 := by rw [hS]; field_simp
    rwa [this] at h1
  have h2' : |θ₂ - γ / β| < S := by rw [hS]; exact h2
  have key : (q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ):ℝ) = q * ((u:ℝ) * (θ₁ - α / β) + (θ₂ - γ / β) + ((u : ℝ) * α + (v : ℝ) * β + γ) / β) - u * q * (θ₁ - p / q) := by
    push_cast; field_simp; ring
  have hua : |(u:ℝ) * (θ₁ - α / β)| ≤ A * (S/100) := by
    rw [abs_mul]; exact mul_le_mul hu h1'.le (abs_nonneg _) hA
  have hud : |(u:ℝ) * q * (θ₁ - p / q)| ≤ A / q := by
    rw [abs_mul, abs_mul, abs_of_pos hqpos]
    have : |θ₁ - (p:ℝ) / q| ≤ 1 / (q:ℝ)^2 := h3.le
    calc |(u:ℝ)| * q * |θ₁ - p / q| ≤ A * q * (1 / (q:ℝ)^2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hu hqpos.le) this (abs_nonneg _) (by positivity)
      _ = A / q := by field_simp
  have hE : |(u:ℝ) * (θ₁ - α / β) + (θ₂ - γ / β) + ((u : ℝ) * α + (v : ℝ) * β + γ) / β| < A * (S/100) + S + S := by
    calc _ ≤ |(u:ℝ) * (θ₁ - α / β)| + |θ₂ - γ / β| + |((u : ℝ) * α + (v : ℝ) * β + γ) / β| := abs_add_three _ _ _
      _ < A * (S/100) + S + S := by linarith
  have hmain : |(q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ):ℝ)| < q * (A * (S/100) + S + S) + A / q := by
    rw [key]
    calc _ ≤ |(q:ℝ) * ((u:ℝ) * (θ₁ - α / β) + (θ₂ - γ / β) + ((u : ℝ) * α + (v : ℝ) * β + γ) / β)| + |(u:ℝ) * q * (θ₁ - p / q)| := abs_sub _ _
      _ < q * (A * (S/100) + S + S) + A / q := by
        rw [abs_mul, abs_of_pos hqpos]
        have := mul_lt_mul_of_pos_left hE hqpos
        linarith
  have hr := round_le ((q:ℝ) * θ₂) (-(u * p + q * v))
  have hfin : (q:ℝ) * |(q:ℝ) * θ₂ - round ((q:ℝ) * θ₂)| < 1.01 * A + 2 := by
    calc (q:ℝ) * |(q:ℝ) * θ₂ - round ((q:ℝ) * θ₂)| ≤ q * |(q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ):ℝ)| := mul_le_mul_of_nonneg_left hr hqpos.le
      _ < q * (q * (A * (S/100) + S + S) + A / q) := mul_lt_mul_of_pos_left hmain hqpos
      _ = (q^2 * S) * (A/100 + 2) + A := by field_simp; ring
      _ ≤ 1 * (A/100 + 2) + A := by gcongr
      _ = 1.01 * A + 2 := by norm_num; ring
  linarith
