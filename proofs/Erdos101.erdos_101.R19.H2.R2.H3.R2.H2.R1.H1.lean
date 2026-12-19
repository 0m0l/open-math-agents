import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1

-- Credit: @longvvy

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H1 := by
  intro T L hL
  let E := (T ×ˢ T).filter (fun e =>
    e.1.1 < e.2.1 ∧
      (T.filter (fun r => r.1 = e.1.1)).card = 3 ∧
      (T.filter (fun r => r.1 = e.2.1)).card = 3 ∧
      ∃ a b : ℝ, e.1.2 = a * e.1.1 + b ∧ e.2.2 = a * e.2.1 + b ∧
        (T.filter (fun q => q.2 = a * q.1 + b)).card = 4)
  refine ⟨E, Finset.filter_subset _ _, ?_, fun _ he => (Finset.mem_filter.mp he).2⟩
  have hex : ∀ l ∈ L, ∃ e ∈ E, e.1.2 = l.1 * e.1.1 + l.2 ∧ e.2.2 = l.1 * e.2.1 + l.2 := by
    intro l hl
    obtain ⟨h4, h2⟩ := hL l hl
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 <
      (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧ (T.filter (fun r => r.1 = q.1)).card = 3)).card)
    obtain ⟨huT, hu_line, hu_col⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvT, hv_line, hv_col⟩ := Finset.mem_filter.mp hv
    have hx_ne : u.1 ≠ v.1 := fun hx => huv (Prod.ext hx (by rw [hu_line, hv_line, hx]))
    have mk_pair : ∀ x y : ℝ × ℝ, x ∈ T → y ∈ T →
        x.2 = l.1 * x.1 + l.2 → y.2 = l.1 * y.1 + l.2 →
        (T.filter (fun r => r.1 = x.1)).card = 3 →
        (T.filter (fun r => r.1 = y.1)).card = 3 →
        x.1 < y.1 → ∃ e ∈ E, e.1.2 = l.1 * e.1.1 + l.2 ∧ e.2.2 = l.1 * e.2.1 + l.2 := by
      intro x y hxT hyT hxl hyl hxc hyc hxy
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxT, hyT⟩,
        hxy, hxc, hyc, l.1, l.2, hxl, hyl, h4⟩, hxl, hyl⟩
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · exact mk_pair u v huT hvT hu_line hv_line hu_col hv_col hlt
    · exact mk_pair v u hvT huT hv_line hu_line hv_col hu_col hgt
  let g (l : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
    if hl : l ∈ L then Classical.choose (hex l hl) else ((0, 0), (0, 0))
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro l hl
    have hl' : l ∈ L := Finset.mem_coe.mp hl
    simp only [g, dif_pos hl']
    exact Finset.mem_coe.mpr (Classical.choose_spec (hex l hl')).1
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 : l₁ ∈ L := Finset.mem_coe.mp hl₁
    have h2 : l₂ ∈ L := Finset.mem_coe.mp hl₂
    simp only [g, dif_pos h1, dif_pos h2] at heq
    obtain ⟨h1E, h1a, h1b⟩ := Classical.choose_spec (hex l₁ h1)
    obtain ⟨_, h2a, h2b⟩ := Classical.choose_spec (hex l₂ h2)
    have hlt : (Classical.choose (hex l₁ h1)).1.1 < (Classical.choose (hex l₁ h1)).2.1 :=
      (Finset.mem_filter.mp h1E).2.1
    rw [← heq] at h2a h2b
    have hdiff : (l₁.1 - l₂.1) *
        ((Classical.choose (hex l₁ h1)).2.1 - (Classical.choose (hex l₁ h1)).1.1) = 0 := by
      linarith
    have ha : l₁.1 = l₂.1 := by rcases mul_eq_zero.mp hdiff with h | h <;> linarith
    have hb : l₁.2 = l₂.2 := by
      have h0 : l₂.1 - l₁.1 = 0 := sub_eq_zero.mpr ha.symm
      have hsub : l₁.2 - l₂.2 = (l₂.1 - l₁.1) * (Classical.choose (hex l₁ h1)).1.1 := by linarith
      exact sub_eq_zero.mp (hsub.trans (by rw [h0, zero_mul]))
    exact Prod.ext ha hb
