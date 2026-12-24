import OMAStatements.S_mo_185755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185755.main := by
  unfold OMA.S_mo_185755.fwH1 OMA.S_mo_185755.fwH2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v x p t
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : p t ^ 2 + v (x t) * p t = p t * (p t + v (x t)) := by ring
      rw [h, mul_eq_zero, add_eq_zero_iff_eq_neg]
    · intro hv hx hp
      have h1 : HasDerivAt (fun s => v (x s)) (deriv v (x t) * (2 * p t + v (x t))) t :=
        hv.hasDerivAt.comp t hx
      have h2 := (hp.pow 2).add (h1.mul hp)
      refine h2.deriv.trans ?_
      push_cast
      ring
    · intro h; rw [h]; ring
    · intro h; rw [h]; refine ⟨by ring, by ring, by ring⟩
  · intro a b z p
    have key : Complex.normSq p + 2 * (p * OMA.S_mo_185755.drift a b z).re = Complex.normSq (p + starRingEnd ℂ (OMA.S_mo_185755.drift a b z)) - Complex.normSq (OMA.S_mo_185755.drift a b z) := by
      generalize OMA.S_mo_185755.drift a b z = w
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    refine ⟨?_, key, ?_, ?_, ?_⟩
    · generalize OMA.S_mo_185755.drift a b z = w
      simp [Complex.mul_re]
      ring
    · rw [key, sub_eq_zero]
    · simp
    · generalize OMA.S_mo_185755.drift a b z = w
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
  · intro a b z hb
    have hd : deriv (OMA.S_mo_185755.drift a b) z = a + 2 * b * z := by
      have h := ((hasDerivAt_id z).const_mul a).add (((hasDerivAt_id z).pow 2).const_mul b)
      refine (h.deriv.trans ?_)
      simp; ring
    have h2b : (2:ℂ) * b ≠ 0 := mul_ne_zero two_ne_zero hb
    refine ⟨?_, hd, ?_, ?_⟩
    · unfold OMA.S_mo_185755.drift
      have h : a * z + b * z ^ 2 = z * (b * z + a) := by ring
      rw [h, mul_eq_zero, eq_div_iff hb, add_eq_zero_iff_eq_neg, mul_comm b z]
    · rw [hd, eq_div_iff h2b, add_comm, add_eq_zero_iff_eq_neg, mul_comm (2*b) z]
    · intro ha
      have e : OMA.S_mo_185755.drift a b (-a / (2 * b)) = -(a ^ 2) / (4 * b) := by
        unfold OMA.S_mo_185755.drift
        field_simp
        ring
      refine ⟨e, ?_⟩
      rw [e]
      exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 ha)) (mul_ne_zero (by norm_num) hb)
  · intro a b z px py v H
    have hx : ∀ qx qy, deriv (fun q => H q qy) qx = 2 * qx + 2 * v.re := by
      intro qx qy
      have h := (((hasDerivAt_id qx).pow 2).add_const (qy^2)).add ((((hasDerivAt_id qx).mul_const v.re).add_const (qy * v.im)).const_mul 2)
      refine (h.deriv.trans ?_)
      simp
    have hy : ∀ qx qy, deriv (fun q => H qx q) qy = 2 * qy + 2 * v.im := by
      intro qx qy
      have h := (((hasDerivAt_id qy).pow 2).const_add (qx^2)).add ((((hasDerivAt_id qy).mul_const v.im).const_add (qx * v.re)).const_mul 2)
      refine (h.deriv.trans ?_)
      simp
    refine ⟨⟨hx _ _, hy _ _⟩, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rw [hx, hy, h1, h2]; constructor <;> ring
    · rintro ⟨h1, h2⟩
      rw [hx, hy, h1, h2]; constructor <;> ring
