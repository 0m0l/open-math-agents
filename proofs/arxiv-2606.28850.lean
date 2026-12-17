import OMAStatements.S_arxiv_2606_28850
import Mathlib

namespace OMA.P260628850
open OMA.S_arxiv_2606_28850

theorem rp (t p : ℝ) (ht : 0 < t) : t ^ p = t ^ (2:ℕ) * t ^ (p - 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; push_cast; ring

theorem rp1 (t p : ℝ) (ht : 0 < t) : t ^ (p + 1) = t ^ (3:ℕ) * t ^ (p - 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; push_cast; ring

noncomputable def Hf (b c p t : ℝ) : ℝ := -c / 4 + t ^ 2 / 16 + (2 * b / (p + 2)) * t ^ (p - 2)

theorem turning_eq (a b c p t : ℝ) (ht : 0 < t) :
    turning a b c p t = -a + t ^ 2 * Hf b c p t := by
  unfold turning Hf; rw [rp t p ht]; ring

theorem cont (a b c p : ℝ) (hp : 4 ≤ p) : Continuous (turning a b c p) := by
  have h := Real.continuous_rpow_const (q := p) (by linarith)
  unfold turning
  fun_prop

theorem Hmono (b c p s t : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (hs : 0 < s) (hst : s < t) :
    Hf b c p s < Hf b c p t := by
  have h1 : s ^ (p - 2) ≤ t ^ (p - 2) := Real.rpow_le_rpow hs.le hst.le (by linarith)
  have hB0 : 0 ≤ 2 * b / (p + 2) := by apply div_nonneg <;> linarith
  unfold Hf
  have := mul_le_mul_of_nonneg_left h1 hB0
  have : s ^ 2 < t ^ 2 := by nlinarith
  linarith

theorem Hroot (a b c p k : ℝ) (ha0 : 0 ≤ a) (hk : 0 < k) (h0 : turning a b c p k = 0) :
    0 ≤ Hf b c p k := by
  rw [turning_eq a b c p k hk] at h0
  have : 0 < k ^ 2 := by positivity
  by_contra hneg; push Not at hneg
  have := mul_neg_of_pos_of_neg this hneg
  linarith

theorem uniq (a b c p s t : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (ha0 : 0 ≤ a) (hs : 0 < s) (hst : s < t)
    (h1 : turning a b c p s = 0) (h2 : turning a b c p t = 0) : False := by
  have hHs := Hroot a b c p s ha0 hs h1
  have hHst := Hmono b c p s t hb hp hs hst
  rw [turning_eq a b c p s hs] at h1; rw [turning_eq a b c p t (hs.trans hst)] at h2
  have hsq : s ^ 2 < t ^ 2 := by nlinarith
  have e1 := mul_pos (show 0 < t ^ 2 by nlinarith) (sub_pos.mpr hHst)
  have e2 := mul_nonneg (sub_nonneg.mpr hsq.le) hHs
  nlinarith

theorem small (a b c p : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (ha0 : 0 ≤ a) (hca : a = 0 → 0 < c) :
    ∃ t0, 0 < t0 ∧ t0 ≤ 1 ∧ turning a b c p t0 < 0 := by
  set E := 1 / 16 + 2 * b / (p + 2) with hE
  have hB0 : 0 ≤ 2 * b / (p + 2) := by apply div_nonneg <;> linarith
  have hE0 : 0 < E := by positivity
  have hsmall : ∀ t, 0 < t → t ≤ 1 → turning a b c p t ≤ -a - c / 4 * t ^ 2 + E * t ^ 4 := by
    intro t ht ht1
    have h1 : t ^ p ≤ t ^ (4:ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 hp
    have h2 : t ^ (4:ℝ) = t ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast t 4
    rw [h2] at h1
    unfold turning
    have := mul_le_mul_of_nonneg_left h1 hB0
    rw [hE]; nlinarith
  rcases ha0.lt_or_eq with hapos | hazero
  · set D := |c| / 4 + E with hD
    have hD0 : 0 < D := by positivity
    refine ⟨min 1 (a / (2 * D)), by positivity, min_le_left _ _, ?_⟩
    set t := min 1 (a / (2 * D)) with ht
    have htp : 0 < t := by positivity
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ a / (2 * D) := min_le_right _ _
    have h := hsmall t htp ht1
    have hsq2 : t ^ 2 ≤ t := by nlinarith
    have hsq : t ^ 4 ≤ t ^ 2 := by nlinarith
    have hc : -c / 4 * t ^ 2 ≤ |c| / 4 * t ^ 2 := by
      have := neg_abs_le c; nlinarith [sq_nonneg t]
    have h3 : t * (2 * D) ≤ a := by rwa [le_div_iff₀ (by positivity)] at ht2
    have h4 : E * t ^ 4 ≤ E * t ^ 2 := mul_le_mul_of_nonneg_left hsq hE0.le
    have h5 : D * t ^ 2 ≤ D * t := mul_le_mul_of_nonneg_left hsq2 hD0.le
    rw [hD] at h5
    nlinarith
  · have hc := hca hazero.symm
    refine ⟨min 1 (c / (8 * E)), by positivity, min_le_left _ _, ?_⟩
    set t := min 1 (c / (8 * E)) with ht
    have htp : 0 < t := by positivity
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ c / (8 * E) := min_le_right _ _
    have h := hsmall t htp ht1
    have h3 : t * (8 * E) ≤ c := by rwa [le_div_iff₀ (by positivity)] at ht2
    have hsq2 : t ^ 2 ≤ t := by nlinarith
    have h6 : E * t ^ 2 ≤ c / 8 := by nlinarith [mul_le_mul_of_nonneg_left hsq2 hE0.le]
    have h4 : E * t ^ 4 ≤ c / 8 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)
      nlinarith
    have : 0 < t ^ 2 := by positivity
    subst hazero
    nlinarith

theorem large (a b c p : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (ha0 : 0 ≤ a) :
    ∃ T, 2 ≤ T ∧ 0 < turning a b c p T := by
  refine ⟨2 * (|c| + a + 1), by have := abs_nonneg c; linarith, ?_⟩
  set T := 2 * (|c| + a + 1) with hT
  have hT2 : 2 ≤ T := by have := abs_nonneg c; linarith
  have hTp : 0 < T := by linarith
  have hB0 : 0 ≤ 2 * b / (p + 2) := by apply div_nonneg <;> linarith
  have h1 : 0 ≤ 2 * b / (p + 2) * T ^ p := mul_nonneg hB0 (Real.rpow_nonneg hTp.le _)
  unfold turning
  have hc : c / 4 * T ^ 2 ≤ |c| / 4 * T ^ 2 := by
    have := le_abs_self c; nlinarith [sq_nonneg T]
  have h16 : T ^ 2 / 16 ≥ (|c| + a + 1) / 4 := by
    rw [hT]; have := abs_nonneg c; nlinarith
  have hT4 : T ^ 4 / 16 ≥ (|c| + a + 1) / 4 * T ^ 2 := by
    have := mul_le_mul_of_nonneg_right h16 (sq_nonneg T); nlinarith
  have hT2' : 4 ≤ T ^ 2 := by nlinarith
  have h7 : (a + 1) / 4 * T ^ 2 ≥ a + 1 := by nlinarith
  nlinarith

theorem react (a b c p k : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (ha0 : 0 ≤ a) (hk : 0 < k)
    (h0 : turning a b c p k = 0) : 0 < reaction a b c p k := by
  have hHk := Hroot a b c p k ha0 hk h0
  have hX : 0 ≤ k ^ (p - 2) := Real.rpow_nonneg hk.le _
  have e0 := h0
  rw [turning_eq a b c p k hk] at e0
  unfold reaction
  rw [rp1 k p hk]
  unfold Hf at hHk e0
  have hp2 : 0 < p + 2 := by linarith
  have hk3 : 0 < k ^ 3 := by positivity
  have hbp : 0 ≤ b * (p - 2) / (p + 2) := by apply div_nonneg _ hp2.le; nlinarith
  have hbB : b = 4 * b / (p + 2) + b * (p - 2) / (p + 2) := by field_simp; ring
  have hrewrite : -a * k - c / 2 * k ^ (3:ℕ) + 3 / 16 * k ^ (5:ℕ) + b * (k ^ (3:ℕ) * k ^ (p - 2))
      = k ^ 3 * ((-c / 4 + k ^ 2 / 16 + 2 * b / (p + 2) * k ^ (p - 2)) + k ^ 2 / 16
        + b * (p - 2) / (p + 2) * k ^ (p - 2))
        + k * (-a + k ^ 2 * (-c / 4 + k ^ 2 / 16 + 2 * b / (p + 2) * k ^ (p - 2))) := by
    conv_lhs => rw [hbB]
    ring
  rw [hrewrite, e0, mul_zero, add_zero]
  apply mul_pos hk3
  have : 0 < k ^ 2 / 16 := by positivity
  have : 0 ≤ b * (p - 2) / (p + 2) * k ^ (p - 2) := mul_nonneg hbp hX
  linarith

end OMA.P260628850

open OMA.S_arxiv_2606_28850 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcase a
  have ha0 : 0 ≤ a := by rcases hcase with h | ⟨h, _⟩ <;> simp only [a] <;> linarith
  have hca : a = 0 → 0 < c := by
    intro h0; rcases hcase with h | ⟨_, _, h⟩
    · simp only [a] at h0; linarith
    · exact h
  clear_value a
  obtain ⟨t0, ht0, ht01, hft0⟩ := OMA.P260628850.small a b c p hb hp ha0 hca
  obtain ⟨T, hT2, hfT⟩ := OMA.P260628850.large a b c p hb hp ha0
  obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := intermediate_value_Icc (show t0 ≤ T by linarith)
    (OMA.P260628850.cont a b c p hp).continuousOn ⟨hft0.le, hfT.le⟩
  have hkpos : 0 < k := lt_of_lt_of_le ht0 hk1
  refine ⟨⟨k, ⟨hkpos, hk⟩, fun y ⟨hy0, hy⟩ => ?_⟩, fun k hk h0 =>
    OMA.P260628850.react a b c p k hb hp ha0 hk h0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact OMA.P260628850.uniq a b c p y k hb hp ha0 hy0 h hy hk
  · exact OMA.P260628850.uniq a b c p k y hb hp ha0 hkpos h hk hy
