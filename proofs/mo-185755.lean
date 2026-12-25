import OMAStatements.S_mo_185755
import Mathlib

open OMA.S_mo_185755 in
theorem OMA.solution : type_of% @OMA.S_mo_185755.main := by
  unfold fwH1 fwH2
  refine ⟨fun v x p t => ⟨?_, fun hv hx hp => ?_, fun h => by rw [h]; ring, fun h => by rw [h]; exact ⟨by ring, by ring, by ring⟩⟩, fun a b z p => ?_, fun a b z hb => ?_, ?_⟩
  · rw [show p t ^ 2 + v (x t) * p t = p t * (p t + v (x t)) by ring, mul_eq_zero, add_eq_zero_iff_eq_neg]
  · refine ((hp.pow 2).add ((hv.hasDerivAt.comp t hx).mul hp)).deriv.trans ?_
    simp
    ring
  · generalize drift a b z = w
    have key : Complex.normSq p + 2 * (p * w).re = Complex.normSq (p + starRingEnd ℂ w) - Complex.normSq w := by
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    refine ⟨?_, key, by rw [key, sub_eq_zero], by simp, ?_⟩ <;>
    simp [Complex.normSq_apply, Complex.mul_re] <;> ring
  · have hd : deriv (drift a b) z = a + 2 * b * z := by
      refine (((hasDerivAt_id z).const_mul a).add (((hasDerivAt_id z).pow 2).const_mul b)).deriv.trans ?_
      simp; ring
    have e : drift a b (-a / (2 * b)) = -(a ^ 2) / (4 * b) := by
      unfold drift
      field_simp
      ring
    refine ⟨?_, hd, ?_, fun ha => ⟨e, ?_⟩⟩
    · unfold drift
      rw [show a * z + b * z ^ 2 = z * (b * z + a) by ring, mul_eq_zero, eq_div_iff hb, add_eq_zero_iff_eq_neg, mul_comm b z]
    · rw [hd, eq_div_iff (mul_ne_zero two_ne_zero hb), add_comm, add_eq_zero_iff_eq_neg, mul_comm (2*b) z]
    · rw [e]
      simp [ha, hb]
  · intro a b z px py v H
    have hx : ∀ qx qy, deriv (fun q => H q qy) qx = 2 * qx + 2 * v.re := fun qx qy => by
      refine ((((hasDerivAt_id qx).pow 2).add_const (qy^2)).add ((((hasDerivAt_id qx).mul_const v.re).add_const (qy * v.im)).const_mul 2)).deriv.trans ?_
      simp
    have hy : ∀ qx qy, deriv (fun q => H qx q) qy = 2 * qy + 2 * v.im := fun qx qy => by
      refine ((((hasDerivAt_id qy).pow 2).const_add (qx^2)).add ((((hasDerivAt_id qy).mul_const v.im).const_add (qx * v.re)).const_mul 2)).deriv.trans ?_
      simp
    refine ⟨⟨hx _ _, hy _ _⟩, ?_, ?_⟩ <;>
    · rintro ⟨h1, h2⟩
      rw [hx, hy, h1, h2]; constructor <;> ring
