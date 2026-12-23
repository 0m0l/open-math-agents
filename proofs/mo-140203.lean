import OMAStatements.S_mo_140203
import Mathlib

open OMA.S_mo_140203 in
theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  have hGL : ∀ g : Rat × Rat, 0 < sqNorm2 g →
      dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
    intro g hg
    obtain ⟨g1, g2⟩ := g
    simp only [sqNorm2, dot2] at hg
    have hne : g1 * g1 + g2 * g2 ≠ 0 := ne_of_gt hg
    simp only [gelfandLeray, omega2, dualNormal, sympJ, dot2, sqNorm2]
    constructor
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_self hne]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
        show g1 * -g1 - g2 * g2 = -(g1 * g1 + g2 * g2) by ring, neg_div, div_self hne]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hGL, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn; omega
  · intro u v; simp only [omega2]; constructor <;> ring
  · intro u v; simp only [omega4]; constructor <;> ring
  · intro g; simp only [dot2, sympJ]; ring
  · intro dS dE n c hn hc
    have : n ≠ 0 := ne_of_gt hn
    have : c ≠ 0 := ne_of_gt hc
    constructor
    · ring
    · field_simp
  · intro a b q p ha hb hqp
    have hpos : 0 < sqNorm2 (oscGrad a b q p) := by
      simp only [sqNorm2, dot2, oscGrad]
      rcases hqp with h | h
      · have : 0 < (a * q) * (a * q) := mul_self_pos.mpr (mul_ne_zero (ne_of_gt ha) h)
        nlinarith [mul_self_nonneg (b * p)]
      · have : 0 < (b * p) * (b * p) := mul_self_pos.mpr (mul_ne_zero (ne_of_gt hb) h)
        nlinarith [mul_self_nonneg (a * q)]
    refine ⟨hpos, ?_, (hGL _ hpos).2⟩
    simp only [dot2, sympJ, oscGrad]; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [oscH]; norm_num
    · simp only [oscH]; norm_num
    · simp only [sqNorm2, dot2, oscGrad]; norm_num
    · simp only [sqNorm2, dot2, oscGrad]; norm_num
    · exact (hGL _ (by simp only [sqNorm2, dot2, oscGrad]; norm_num)).2
    · exact (hGL _ (by simp only [sqNorm2, dot2, oscGrad]; norm_num)).2
