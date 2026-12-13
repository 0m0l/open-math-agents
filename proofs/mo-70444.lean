import OMAStatements.S_mo_70444

open OMA.S_mo_70444

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro lam α hlam hα hnint n c hc hEq
  have hne : α ≠ (n : ℝ) := fun h => hnint ⟨n, h⟩
  have hApos : 0 < ∏ i, min 1 (c i / lam) :=
    Finset.prod_pos (fun i _ => lt_min one_pos (div_pos (hc i) hlam))
  have hBpos : 0 < ∏ i, max 1 (c i / lam) :=
    Finset.prod_pos (fun i _ => lt_of_lt_of_le one_pos (le_max_left _ _))
  have bounds : ∀ s : ℝ, 0 < s →
      (∏ i, min 1 (c i / lam)) * (lam / (lam + s)) ^ n ≤ (lam / (lam + s)) ^ α ∧
      (lam / (lam + s)) ^ α ≤ (∏ i, max 1 (c i / lam)) * (lam / (lam + s)) ^ n := by
    intro s hs
    rw [hEq s hs]
    have hu : 0 < lam / (lam + s) := by positivity
    constructor
    · have h : ∏ i, (min 1 (c i / lam) * (lam / (lam + s))) ≤ ∏ i, c i / (c i + s) := by
        apply Finset.prod_le_prod
        · intro i _
          exact mul_nonneg (le_min zero_le_one (div_pos (hc i) hlam).le) hu.le
        · intro i _
          have hci := hc i
          rcases le_total (c i) lam with h | h
          · calc _ ≤ (c i / lam) * (lam / (lam + s)) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le
              _ ≤ _ := by
                rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [mul_pos hci hlam, mul_nonneg (mul_pos hci hlam).le (sub_nonneg.mpr h)]
          · calc _ ≤ 1 * (lam / (lam + s)) :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le
              _ ≤ _ := by
                rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h)]
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    · have h : ∏ i, c i / (c i + s) ≤ ∏ i, (max 1 (c i / lam) * (lam / (lam + s))) := by
        apply Finset.prod_le_prod
        · intro i _
          have hci := hc i
          positivity
        · intro i _
          have hci := hc i
          rcases le_total (c i) lam with h | h
          · calc _ ≤ 1 * (lam / (lam + s)) := by
                  rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h)]
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le
          · calc _ ≤ (c i / lam) * (lam / (lam + s)) := by
                  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [mul_pos hci hlam, mul_nonneg (mul_pos hci hlam).le (sub_nonneg.mpr h)]
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hlim : ∀ e : ℝ, 0 < e →
      Tendsto (fun s : ℝ => (lam / (lam + s)) ^ e) atTop (nhds 0) := by
    intro e he
    have h1 : Tendsto (fun s : ℝ => lam / (lam + s)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ lam tendsto_id)
    have := h1.rpow_const (Or.inr he.le)
    simpa [Real.zero_rpow he.ne'] using this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set B := ∏ i, max 1 (c i / lam)
    have ev := (hlim ((n : ℝ) - α) (by linarith)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / B by positivity))
    obtain ⟨s, hs1, hs2⟩ := (ev.and (eventually_gt_atTop 0)).exists
    have hu : 0 < lam / (lam + s) := by positivity
    have h2 := (bounds s hs2).2
    have h3 : (lam / (lam + s)) ^ n =
        (lam / (lam + s)) ^ ((n : ℝ) - α) * (lam / (lam + s)) ^ α := by
      rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_natCast]
    rw [h3] at h2
    have hpa : 0 < (lam / (lam + s)) ^ α := Real.rpow_pos_of_pos hu α
    have h4 : (lam / (lam + s)) ^ ((n : ℝ) - α) * B < 1 := (lt_div_iff₀ hBpos).mp hs1
    have h5 := mul_lt_mul_of_pos_right h4 hpa
    nlinarith
  · set A := ∏ i, min 1 (c i / lam)
    have ev := (hlim (α - (n : ℝ)) (by linarith)).eventually (gt_mem_nhds hApos)
    obtain ⟨s, hs1, hs2⟩ := (ev.and (eventually_gt_atTop 0)).exists
    have hu : 0 < lam / (lam + s) := by positivity
    have h2 := (bounds s hs2).1
    have h3 : (lam / (lam + s)) ^ α =
        (lam / (lam + s)) ^ (α - (n : ℝ)) * (lam / (lam + s)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu, sub_add_cancel]
    rw [h3] at h2
    have hpn : 0 < (lam / (lam + s)) ^ n := pow_pos hu n
    have h5 := mul_lt_mul_of_pos_right hs1 hpn
    linarith
