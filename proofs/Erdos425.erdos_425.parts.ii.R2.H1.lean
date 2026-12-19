import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R2.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn A hA hd
  have key := hn A hA hd
  set x : ℝ := (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hxp : x ^ (2 * r) = (n : ℝ) ^ (r + 1) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have e : ((r : ℝ) + 1) / (2 * r) * ((2 * r : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [e, Real.rpow_natCast]
  have hCx : 0 ≤ ((C : ℝ) + 1) * x := by positivity
  by_cases hle : A.card ≤ Nat.primeCounting n
  · have : (A.card : ℝ) ≤ Nat.primeCounting n := by exact_mod_cast hle
    linarith
  · push_neg at hle
    set d := A.card - Nat.primeCounting n with hd'
    have hcardN : A.card = Nat.primeCounting n + d := by omega
    have h1 : ((d : ℝ)) ^ (2 * r) ≤ (C : ℝ) * (n : ℝ) ^ (r + 1) := by exact_mod_cast key
    have h2 : (C : ℝ) ≤ ((C : ℝ) + 1) ^ (2 * r) := by
      have h1' : (1 : ℝ) ≤ (C : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C]
      calc (C : ℝ) ≤ (C : ℝ) + 1 := by linarith
        _ = ((C : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((C : ℝ) + 1) ^ (2 * r) := pow_le_pow_right₀ h1' (by omega)
    have h3 : ((d : ℝ)) ^ (2 * r) ≤ (((C : ℝ) + 1) * x) ^ (2 * r) := by
      rw [mul_pow, hxp]
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 : (d : ℝ) ≤ ((C : ℝ) + 1) * x :=
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hCx (by omega)).mp h3
    rw [hcardN]
    push_cast
    linarith
