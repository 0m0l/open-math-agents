import OMAStatements.S_mo_339568

open OMA.S_mo_339568

private theorem small_square (C F : ℝ) (hC : 0 < C) (hF : 0 < F) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 < t → t < s → t < 1 ∧ C * t ^ 2 < F := by
  have hq : 0 < F / C := div_pos hF hC
  refine ⟨min 1 (Real.sqrt (F / C)), lt_min zero_lt_one (Real.sqrt_pos.2 hq), ?_⟩
  intro t ht hs
  have ht1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hts := lt_of_lt_of_le hs (min_le_right _ _)
  have hsq : t ^ 2 < F / C := by
    calc
      t ^ 2 < (Real.sqrt (F / C)) ^ 2 := by
        have hprod := mul_pos (sub_pos.mpr hts)
          (add_pos (Real.sqrt_pos.2 hq) ht)
        nlinarith only [hprod]
      _ = F / C := Real.sq_sqrt hq.le
  exact ⟨ht1, by simpa [mul_comm] using (lt_div_iff₀ hC).mp hsq⟩

private theorem sphere_positive {n : ℕ} (hn : 2 ≤ n) : 0 < sphereScal n := by
  have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold sphereScal
  exact mul_pos (by linarith) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_339568.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F D hB hF hD
    obtain ⟨s, hs, hsmall⟩ := small_square (B + D + 1) F (by linarith) hF
    refine ⟨s, hs, ?_⟩
    intro RB RF A t hRB hRF hA ht hts
    obtain ⟨ht1, hsq⟩ := hsmall t ht hts
    have ht2 : 0 < t ^ 2 := pow_pos ht _
    have ht2le : t ^ 2 ≤ 1 := by
      have hprod := mul_nonneg (sub_nonneg.mpr ht1.le) (add_nonneg zero_le_one ht.le)
      nlinarith only [hprod]
    have hDA : t ^ 2 * A ≤ D :=
      (mul_le_mul_of_nonneg_left hA ht2.le).trans
        (by simpa using mul_le_mul_of_nonneg_right ht2le hD)
    have hdiv : B + D + 1 < RF / t ^ 2 :=
      (lt_div_iff₀ ht2).2 (hsq.trans_le hRF)
    unfold oneillR
    rw [inv_pow, mul_comm ((t ^ 2)⁻¹) RF, ← div_eq_mul_inv]
    linarith
  · intro n B hn hB
    obtain ⟨s, hs, hsmall⟩ := small_square (B + 1) (sphereScal n)
      (by linarith) (sphere_positive hn)
    refine ⟨s, hs, ?_⟩
    intro RM r hRM hr hrs
    have hdiv : B + 1 < sphereScal n / r ^ 2 :=
      (lt_div_iff₀ (pow_pos hr 2)).2 (hsmall r hr hrs).2
    linarith
  · intro n m
    refine ⟨fun hn => sphere_positive hn, by norm_num [sphereScal], ?_,
      by norm_num [hpScal], by norm_num [hpScal]⟩
    intro hm
    have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    unfold hpScal
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  · intro R S _ _ α x y F hF
    refine ⟨by simp [hF], by simp [hF], ?_⟩
    intro hx hy
    simp [hx, hy]
