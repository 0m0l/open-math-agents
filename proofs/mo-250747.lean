import OMAStatements.S_mo_250747

open OMA.S_mo_250747 Set

private noncomputable def q (μ s t x : ℝ) : ℝ :=
  x - (1 - μ) * s / (x + μ)^2 - μ * t / (x - (1 - μ))^2

private noncomputable def p (μ s t x : ℝ) : ℝ :=
  x * (x + μ)^2 * (x - (1 - μ))^2 -
    (1 - μ) * s * (x - (1 - μ))^2 - μ * t * (x + μ)^2

private theorem pos_term {x : ℝ} (h : 0 < x) :
    x / |x|^3 = 1 / x^2 := by
  rw [abs_of_pos h]
  field_simp
  <;> ring

private theorem neg_term {x : ℝ} (h : x < 0) :
    x / |x|^3 = -1 / x^2 := by
  rw [abs_of_neg h]
  field_simp
  <;> ring

private theorem term_le {x y : ℝ} (h : x < y) (hs : y < 0 ∨ 0 < x) :
    y / |y|^3 ≤ x / |x|^3 := by
  rcases hs with hn | hp
  · rw [neg_term hn, neg_term (lt_trans h hn)]
    have hh : y^2 ≤ x^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < -x-y by linarith)]
    have hp' : 0 < y^2 := sq_pos_of_neg hn
    have := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) hp' hh
    simpa only [neg_div] using neg_le_neg this
  · rw [pos_term hp, pos_term (lt_trans hp h)]
    have hh : x^2 ≤ y^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+y by linarith)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hh

private theorem force_lt {μ x y : ℝ} (hm : 0 < μ) (hm' : μ < 1)
    (h : x < y) (h1 : y < -μ ∨ -μ < x) (h2 : y < 1-μ ∨ 1-μ < x) :
    force μ x < force μ y := by
  have hA := term_le (show x+μ < y+μ by linarith)
    (show y+μ < 0 ∨ 0 < x+μ by rcases h1 with a|a <;> [left; right] <;> linarith)
  have hB := term_le (show x-(1-μ) < y-(1-μ) by linarith)
    (show y-(1-μ) < 0 ∨ 0 < x-(1-μ) by rcases h2 with a|a <;> [left; right] <;> linarith)
  have ha := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-μ by linarith)
  have hb := mul_le_mul_of_nonneg_left hB hm.le
  unfold force
  simp only [mul_div_assoc]
  linarith

private theorem p_eq {μ s t x : ℝ} (ha : x ≠ -μ) (hb : x ≠ 1-μ) :
    p μ s t x = q μ s t x * (x+μ)^2 * (x-(1-μ))^2 := by
  have h1 : x+μ ≠ 0 := by intro h; apply ha; linarith
  have h2 : x-(1-μ) ≠ 0 := sub_ne_zero.mpr hb
  unfold p q
  field_simp
  <;> ring

private theorem left_q {μ x : ℝ} (h : x < -μ) :
    force μ x = q μ (-1) (-1) x := by
  unfold force q
  have h1 := neg_term (show x+μ < 0 by linarith)
  have h2 := neg_term (show x-(1-μ) < 0 by linarith)
  simp only [mul_div_assoc, h1, h2]

private theorem mid_q {μ x : ℝ} (h : -μ < x) (h' : x < 1-μ) :
    force μ x = q μ 1 (-1) x := by
  unfold force q
  simp only [mul_div_assoc, pos_term (show 0 < x+μ by linarith),
    neg_term (show x-(1-μ) < 0 by linarith)]

private theorem right_q {μ x : ℝ} (h : 1-μ < x) :
    force μ x = q μ 1 1 x := by
  unfold force q
  simp only [mul_div_assoc, pos_term (show 0 < x+μ by linarith),
    pos_term (show 0 < x-(1-μ) by linarith)]

private theorem root_between {μ s t a b : ℝ} (hab : a ≤ b)
    (ha : p μ s t a < 0) (hb : 0 < p μ s t b) :
    ∃ x, a < x ∧ x < b ∧ p μ s t x = 0 := by
  have hc : Continuous (p μ s t) := by unfold p; fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hab hc.continuousOn
    (show 0 ∈ Icc (p μ s t a) (p μ s t b) from ⟨ha.le, hb.le⟩)
  have hx1 : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hx2 : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  exact ⟨x, hx1, hx2, hz⟩

private theorem q_zero {μ s t x : ℝ} (ha : x ≠ -μ) (hb : x ≠ 1-μ)
    (h : p μ s t x = 0) : q μ s t x = 0 := by
  rw [p_eq ha hb] at h
  have h1 : x+μ ≠ 0 := by intro hz; apply ha; linarith
  have h2 : x-(1-μ) ≠ 0 := sub_ne_zero.mpr hb
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ h2))).resolve_right (pow_ne_zero _ h1)

theorem OMA.solution : type_of% @OMA.S_mo_250747.main := by
  intro μ hm hn
  have hpa (s t : ℝ) : p μ s t (-μ) = -(1-μ)*s := by unfold p; ring
  have hpb (s t : ℝ) : p μ s t (1-μ) = -μ*t := by unfold p; ring
  have hbnd (x : ℝ) (hx : x ≤ -1 ∨ 2 ≤ x) (hA : 1 ≤ (x+μ)^2) (hB : 1 ≤ (x-(1-μ))^2) :
      (1-μ)/(x+μ)^2 + μ/(x-(1-μ))^2 ≤ 1 := by
    have h1 : (1-μ)/(x+μ)^2 ≤ 1-μ := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg (show 0 ≤ 1-μ by linarith) (sub_nonneg.mpr hA)])
    have h2 : μ/(x-(1-μ))^2 ≤ μ := (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hB)])
    linarith
  have hl : p μ (-1) (-1) (-2) < 0 := by
    rw [p_eq (by linarith) (by linarith)]
    have h := hbnd (-2) (Or.inl (by norm_num)) (by nlinarith [sq_nonneg (μ-1)]) (by nlinarith [sq_nonneg (μ-2)])
    have hq : q μ (-1) (-1) (-2) < 0 := by unfold q; simp only [mul_neg_one, neg_div]; linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (sq_pos_of_neg (by linarith))) (sq_pos_of_neg (by linarith))
  have hr : 0 < p μ 1 1 2 := by
    rw [p_eq (by linarith) (by linarith)]
    have h := hbnd 2 (Or.inr le_rfl) (by nlinarith [sq_nonneg μ]) (by nlinarith [sq_nonneg μ])
    have hq : 0 < q μ 1 1 2 := by unfold q; simp only [mul_one]; linarith
    exact mul_pos (mul_pos hq (sq_pos_of_pos (by linarith))) (sq_pos_of_pos (by linarith))
  obtain ⟨a, _, ha, hza⟩ := root_between (show (-2:ℝ) ≤ -μ by linarith) hl (by rw [hpa]; nlinarith)
  obtain ⟨b, hb, hb', hzb⟩ := root_between (show -μ ≤ 1-μ by linarith)
    (show p μ 1 (-1) (-μ) < 0 by rw [hpa]; nlinarith)
    (show 0 < p μ 1 (-1) (1-μ) by rw [hpb]; nlinarith)
  obtain ⟨c, hc, _, hzc⟩ := root_between (show 1-μ ≤ 2 by linarith)
    (by rw [hpb]; nlinarith) hr
  have za : force μ a = 0 := by rw [left_q ha]; exact q_zero (by linarith) (by linarith) hza
  have zb : force μ b = 0 := by rw [mid_q hb hb']; exact q_zero (by linarith) (by linarith) hzb
  have zc : force μ c = 0 := by rw [right_q hc]; exact q_zero (by linarith) (by linarith) hzc
  apply Set.ncard_eq_three.mpr
  refine ⟨a,b,c,by linarith,by linarith,by linarith,?_⟩
  ext x
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have uniq (r : ℝ) (zr : force μ r = 0)
        (h1 : x < -μ ∧ r < -μ ∨ -μ < x ∧ -μ < r)
        (h2 : x < 1-μ ∧ r < 1-μ ∨ 1-μ < x ∧ 1-μ < r) : x = r := by
      rcases lt_trichotomy x r with h|h|h
      · have hh := force_lt hm hn h (by rcases h1 with h1|h1 <;> tauto) (by rcases h2 with h2|h2 <;> tauto)
        linarith
      · exact h
      · have hh := force_lt hm hn h (by rcases h1 with h1|h1 <;> tauto) (by rcases h2 with h2|h2 <;> tauto)
        linarith
    rcases lt_or_gt_of_ne hx with h|h
    · exact Or.inl (uniq a za (Or.inl ⟨h,ha⟩) (Or.inl ⟨by linarith,by linarith⟩))
    · rcases lt_or_gt_of_ne hy with k|k
      · exact Or.inr (Or.inl (uniq b zb (Or.inr ⟨h,hb⟩) (Or.inl ⟨k,hb'⟩)))
      · exact Or.inr (Or.inr (uniq c zc (Or.inr ⟨h,by linarith⟩) (Or.inr ⟨k,hc⟩)))
  · rintro (rfl|rfl|rfl) <;> exact ⟨by linarith,by linarith,by assumption⟩
