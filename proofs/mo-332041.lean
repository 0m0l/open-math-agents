import OMAStatements.S_mo_332041
import Mathlib
-- Credit: @pankajarm

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  set a := ‖u‖ with ha_def
  set b := ‖v‖ with hb_def
  set s := ⟪u, v⟫ with hs_def
  set x := a ^ (p - 2) with hx_def
  set y := b ^ (p - 2) with hy_def
  have hq : 0 ≤ p - 2 := by linarith
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hI : ⟪x • u - y • v, u - v⟫ = x * a ^ 2 + y * b ^ 2 - (x + y) * s := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm u v]
    rw [← ha_def, ← hb_def, ← hs_def]
    ring
  have hs : s ≤ a * b := real_inner_le_norm u v
  have hmono : 0 ≤ (x * a - y * b) * (a - b) := by
    rcases le_total a b with h | h
    · have hxy : x ≤ y := Real.rpow_le_rpow ha h hq
      have : x * a ≤ y * b := mul_le_mul hxy h ha hy
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hxy : y ≤ x := Real.rpow_le_rpow hb h hq
      have : y * b ≤ x * a := mul_le_mul hxy h hb hx
      exact mul_nonneg (by linarith) (by linarith)
  have hsplit : x * a ^ 2 + y * b ^ 2 - (x + y) * s =
      (x + y) * (a * b - s) + (x * a - y * b) * (a - b) := by ring
  have hfirst : 0 ≤ (x + y) * (a * b - s) := mul_nonneg (by linarith) (by linarith)
  rw [hI, hsplit]
  refine ⟨by linarith, ?_, ?_⟩
  · intro h0
    have h1 : (x + y) * (a * b - s) = 0 := by linarith
    have h2 : (x * a - y * b) * (a - b) = 0 := by linarith
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hbpos : 0 < b := lt_of_le_of_lt ha hlt
        have hypos : 0 < y := Real.rpow_pos_of_pos hbpos _
        have hxy : x ≤ y := Real.rpow_le_rpow ha hlt.le hq
        have : x * a ≤ y * a := mul_le_mul_of_nonneg_right hxy ha
        have h3 : 0 < (y * b - x * a) * (b - a) := by
          apply mul_pos _ (by linarith)
          nlinarith
        nlinarith
      · have hapos : 0 < a := lt_of_le_of_lt hb hlt
        have hxpos : 0 < x := Real.rpow_pos_of_pos hapos _
        have hxy : y ≤ x := Real.rpow_le_rpow hb hlt.le hq
        have : y * b ≤ x * b := mul_le_mul_of_nonneg_right hxy hb
        have h3 : 0 < (x * a - y * b) * (a - b) := by
          apply mul_pos _ (by linarith)
          nlinarith
        linarith
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hu : u = 0 := norm_eq_zero.1 ha0.symm
      have hv : v = 0 := norm_eq_zero.1 (by rw [← hb_def, ← hab, ← ha0])
      rw [hu, hv]
    · have hxpos : 0 < x := Real.rpow_pos_of_pos hapos _
      have hss : s = a * b := by
        have : a * b - s = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · linarith
          · exact h
        linarith
      have hn : ‖u - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← ha_def, ← hb_def, ← hs_def, hss, hab]; ring
      have : ‖u - v‖ = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hn
        exact this
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · intro huv
    have hab : a = b := by rw [ha_def, hb_def, huv]
    have hs2 : s = a * b := by rw [hs_def, ha_def, hb_def, huv, real_inner_self_eq_norm_sq]; ring
    rw [hs2, hab]; ring
