import OMAStatements.S_mo_283355
import Mathlib

namespace OMA_H_S

lemma mob (a b c d : ℝ) (z : ℂ) (h : a * d - b * c = 1) (hz : 0 < z.im) :
      ((c : ℂ) * z + (d : ℂ)) ≠ 0 ∧
      (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 ∧
      0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im := by
  have hne : ((c : ℂ) * z + (d : ℂ)) ≠ 0 := by
    intro h0
    have hi := congrArg Complex.im h0
    have hr := congrArg Complex.re h0
    simp at hi hr
    rcases hi with hc | hc
    · subst hc
      simp at hr
      subst hr
      simp at h
    · linarith
  have him : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
    rw [Complex.div_im, Complex.sq_norm, div_sub_div_same]
    congr 1
    simp
    linear_combination z.im * h
  refine ⟨hne, him, ?_⟩
  rw [him]
  have : 0 < ‖(c : ℂ) * z + (d : ℂ)‖ := norm_pos_iff.mpr hne
  positivity

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_283355.main := by
  refine ⟨OMA_H_S.mob, ?_, ?_, ?_⟩
  · intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ z₁ z₂ h1 h2 hz1 hz2
    obtain ⟨n1, e1, _⟩ := OMA_H_S.mob a₁ b₁ c₁ d₁ z₁ h1 hz1
    obtain ⟨n2, e2, _⟩ := OMA_H_S.mob a₂ b₂ c₂ d₂ z₂ h2 hz2
    rw [e1, e2, div_mul_div_comm]
    have p1 : 0 < ‖(c₁ : ℂ) * z₁ + d₁‖ := norm_pos_iff.mpr n1
    have p2 : 0 < ‖(c₂ : ℂ) * z₂ + d₂‖ := norm_pos_iff.mpr n2
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_iff_one_le_right (mul_pos hz1 hz2)
  · intro e1 e2 z1 z2 h
    linear_combination (z1.im * z2.im * (e1 * e2 + 1)) * h
  · intro z1 z2 h1 h2
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have a1 : 0 < z1.im ^ 2 := by positivity
    have a2 : 0 < z2.im ^ 2 := by positivity
    have key : (z1.re * z1.re + z1.im * z1.im) * (z2.re * z2.re + z2.im * z2.im) - z1.im^2 * z2.im^2
        = z1.re^2 * z2.re^2 + z1.re^2 * z2.im^2 + z2.re^2 * z1.im^2 := by ring
    have n1 : 0 ≤ z1.re^2 * z2.re^2 := by positivity
    have n2 : 0 ≤ z1.re^2 * z2.im^2 := by positivity
    have n3 : 0 ≤ z2.re^2 * z1.im^2 := by positivity
    refine ⟨by linarith, ?_, ?_⟩
    · intro h
      have q2 : z1.re^2 * z2.im^2 = 0 := by linarith
      have q3 : z2.re^2 * z1.im^2 = 0 := by linarith
      exact ⟨by simpa [h2.ne'] using q2, by simpa [h1.ne'] using q3⟩
    · rintro ⟨r1, r2⟩
      rw [r1, r2]; ring
