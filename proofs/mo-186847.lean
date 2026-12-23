import OMAStatements.S_mo_186847

open OMA.S_mo_186847

namespace OMA.P_mo_186847

noncomputable def F (s c x : ℝ) : ℝ := min x (s + (x - s) / c)
def G (s c y : ℝ) : ℝ := max y (s + c * (y - s))

lemma F_le (s c x : ℝ) (hc : 1 < c) (hx : x ≤ s) : F s c x = x := by
  unfold F
  apply min_eq_left
  have : x - s ≤ (x - s) / c := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

lemma F_gt (s c x : ℝ) (hc : 1 < c) (hx : s < x) : F s c x = s + (x - s) / c := by
  unfold F
  apply min_eq_right
  have : (x - s) / c ≤ x - s := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma G_le (s c y : ℝ) (hc : 1 < c) (hy : y ≤ s) : G s c y = y := by
  unfold G
  apply max_eq_left
  nlinarith

lemma G_gt (s c y : ℝ) (hc : 1 < c) (hy : s < y) : G s c y = s + c * (y - s) := by
  unfold G
  apply max_eq_right
  nlinarith

lemma FG (s c y : ℝ) (hc : 1 < c) : F s c (G s c y) = y := by
  by_cases h : y ≤ s
  · rw [G_le s c y hc h, F_le s c y hc h]
  · push_neg at h
    have h2 : s < s + c * (y - s) := by nlinarith
    rw [G_gt s c y hc h, F_gt s c _ hc h2]
    have hc0 : c ≠ 0 := by positivity
    rw [show s + c * (y - s) - s = c * (y - s) by ring, mul_div_cancel_left₀ _ hc0]
    ring

lemma GF (s c x : ℝ) (hc : 1 < c) : G s c (F s c x) = x := by
  by_cases h : x ≤ s
  · rw [F_le s c x hc h, G_le s c x hc h]
  · push_neg at h
    have h2 : s < s + (x - s) / c := by
      have : 0 < (x - s) / c := div_pos (by linarith) (by linarith)
      linarith
    rw [F_gt s c x hc h, G_gt s c _ hc h2]
    have hc0 : c ≠ 0 := by positivity
    rw [show s + (x - s) / c - s = (x - s) / c by ring, mul_div_cancel₀ _ hc0]
    ring

lemma constants_eq (s c : ℝ) (hs : 0 < s) (hc : 1 < c) :
    bijectiveConstants (F s c) (G s c) = Set.Ici 1 := by
  ext k
  simp only [bijectiveConstants, Set.mem_setOf_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hk, r, hr, H⟩
    have hm : 0 < min r s := lt_min hr hs
    have hy : 0 < min r s / 2 := half_pos hm
    have hyr : min r s / 2 < r := by linarith [min_le_left r s]
    have hys : min r s / 2 ≤ s := by linarith [min_le_right r s]
    have := H 0 (min r s / 2) (by simpa using hr) (by rw [abs_of_pos hy]; exact hyr)
    rw [G_le s c _ hc hys, F_le s c 0 hc hs.le, zero_sub, abs_neg, sub_zero,
      abs_of_pos hy] at this
    nlinarith
  · intro hk
    refine ⟨by linarith, s, hs, fun x y hx hy => ?_⟩
    rw [F_le s c x hc (le_of_lt (lt_of_abs_lt hx)), G_le s c y hc (le_of_lt (lt_of_abs_lt hy)),
      abs_sub_comm]
    nlinarith [abs_nonneg (y - x)]

end OMA.P_mo_186847

open OMA.P_mo_186847 in
theorem OMA.solution : type_of% @OMA.S_mo_186847.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ F p q hne k hk
    obtain ⟨k0, hk0mem, hk0lt⟩ := exists_lt_of_csInf_lt hne hk
    obtain ⟨hk0pos, r, hr, H⟩ := hk0mem
    refine ⟨hk0pos.trans hk0lt, r, hr, fun x y hx hy => (H x y hx hy).trans ?_⟩
    gcongr
  · intro a ha
    have hapos : 0 < |a| := abs_pos.mpr ha
    have : bijectiveConstants (fun x => a * x) (fun y => y / a) = Set.Ici (1 / |a|) := by
      ext k
      simp only [bijectiveConstants, Set.mem_setOf_eq, Set.mem_Ici]
      constructor
      · rintro ⟨hk, r, hr, H⟩
        have hr2 : 0 < r / 2 := half_pos hr
        have := H 0 (r / 2) (by simpa using hr) (by rw [abs_of_pos hr2]; linarith)
        have e1 : |(0:ℝ) - r / 2 / a| = (r / 2) * (1 / |a|) := by
          rw [zero_sub, abs_neg, abs_div, abs_of_pos hr2]; ring
        have e2 : |r / 2 - a * 0| = r / 2 := by
          rw [mul_zero, sub_zero, abs_of_pos hr2]
        rw [e1, e2] at this
        nlinarith
      · intro hk
        refine ⟨lt_of_lt_of_le (by positivity) hk, 1, one_pos, fun x y _ _ => ?_⟩
        have e : x - y / a = -(y - a * x) / a := by field_simp; ring
        rw [e, abs_div, abs_neg, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    rw [this, csInf_Ici]
  · intro r k hr hk
    have hs : 0 < r / 2 := half_pos hr
    have hc : 1 < 4 * k := by linarith
    refine ⟨F (r / 2) (4 * k), G (r / 2) (4 * k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold F; exact continuous_id.min (by fun_prop)
    · unfold G; exact continuous_id.max (by fun_prop)
    · intro y; exact FG _ _ y hc
    · intro x; exact GF _ _ x hc
    · exact F_le _ _ 0 hc hs.le
    · rw [constants_eq _ _ hs hc, csInf_Ici]
    · refine ⟨0, 3 * r / 4, by simpa using hr, by rw [abs_of_pos (by linarith)]; linarith, ?_⟩
      rw [F_le _ _ 0 hc hs.le, G_gt _ _ _ hc (by linarith), sub_zero, zero_sub, abs_neg,
        abs_of_pos (by linarith), abs_of_pos (by nlinarith)]
      nlinarith
