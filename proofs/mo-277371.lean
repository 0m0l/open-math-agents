import OMAStatements.S_mo_277371
import Mathlib

theorem F277371 (t : ℝ) (z : OMA.S_mo_277371.H) : (OMA.S_mo_277371.flow t z).val = z.val + t * Complex.I := rfl

theorem I277371 (t : ℝ) : Isometry (OMA.S_mo_277371.flow t) := by
  refine Isometry.of_dist_eq fun z w => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, F277371, F277371, dist_eq_norm, dist_eq_norm]
  congr 1; ring

theorem G277371 (z x : ℂ) (a : ℝ) (ha : 0 < a) (h1 : ‖z - x‖ = a) (h2 : ‖(z + a) - x‖ = 2 * a) :
    x.re = z.re - a := by
  have e1 : (z - x).re ^ 2 + (z - x).im ^ 2 = a ^ 2 := by
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]; ring
  have e2 : ((z + a) - x).re ^ 2 + ((z + a) - x).im ^ 2 = (2 * a) ^ 2 := by
    rw [← h2, Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im, Complex.add_im,
    Complex.ofReal_im, add_zero] at e1 e2
  nlinarith

theorem R277371 (z w : OMA.S_mo_277371.H) (f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H) (hf : f z = w)
    (hlt : w.val.re < z.val.re) : False := by
  set a : ℝ := (w.val.re + z.val.re) / 2 with ha
  have hw0 := w.property
  have ha0 : 0 < a := by rw [ha]; linarith
  let v : OMA.S_mo_277371.H := ⟨w.val + a, by simp; linarith⟩
  set v' := f.symm v with hv'
  have d1 : dist z v' = a := by
    rw [← f.dist_eq, hf, hv', f.apply_symm_apply, Subtype.dist_eq, dist_eq_norm]
    simp [v, abs_of_pos ha0]
  have d1' : ‖z.val - v'.val‖ = a := by rw [← dist_eq_norm, ← Subtype.dist_eq]; exact d1
  have hre : (2 * z.val - v'.val).re > 0 := by
    have : v'.val.re - z.val.re ≤ ‖z.val - v'.val‖ := by
      calc v'.val.re - z.val.re ≤ |(z.val - v'.val).re| := by
            rw [Complex.sub_re]; linarith [neg_le_abs (z.val.re - v'.val.re)]
        _ ≤ ‖z.val - v'.val‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.mul_re]; norm_num; linarith
  let u : OMA.S_mo_277371.H := ⟨2 * z.val - v'.val, hre⟩
  have d2 : dist z u = a := by
    rw [Subtype.dist_eq, dist_eq_norm, ← d1']
    show ‖z.val - (2 * z.val - v'.val)‖ = _
    rw [show z.val - (2 * z.val - v'.val) = -(z.val - v'.val) by ring, norm_neg]
  have d3 : dist v' u = 2 * a := by
    rw [Subtype.dist_eq, dist_eq_norm, ← d1']
    show ‖v'.val - (2 * z.val - v'.val)‖ = _
    rw [show v'.val - (2 * z.val - v'.val) = -(2 : ℂ) * (z.val - v'.val) by ring, norm_mul]; simp
  have e1 : ‖w.val - (f u).val‖ = a := by
    rw [← dist_eq_norm, ← Subtype.dist_eq, ← hf, f.dist_eq]; exact d2
  have e2 : ‖(w.val + a) - (f u).val‖ = 2 * a := by
    have : dist (f v') (f u) = 2 * a := by rw [f.dist_eq]; exact d3
    rw [hv', f.apply_symm_apply, Subtype.dist_eq, dist_eq_norm] at this
    exact this
  have := G277371 w.val (f u).val a ha0 e1 e2
  have := (f u).property
  rw [ha] at *; linarith

theorem OMA.solution : type_of% @OMA.S_mo_277371.main := by
  have key : ∀ z w : OMA.S_mo_277371.H, (∃ f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H, f z = w) ↔ z.val.re = w.val.re := by
    intro z w
    constructor
    · rintro ⟨f, hf⟩
      rcases lt_trichotomy w.val.re z.val.re with h | h | h
      · exact (R277371 z w f hf h).elim
      · exact h.symm
      · exact (R277371 w z f.symm (by rw [← hf, f.symm_apply_apply]) h).elim
    · intro h
      set t := w.val.im - z.val.im
      refine ⟨⟨⟨OMA.S_mo_277371.flow t, OMA.S_mo_277371.flow (-t), fun x => ?_, fun x => ?_⟩, I277371 t⟩, ?_⟩
      · apply Subtype.ext; simp [F277371]
      · apply Subtype.ext; simp [F277371]
      · apply Subtype.ext
        show z.val + t * Complex.I = w.val
        apply Complex.ext <;> simp [t, h]
  refine ⟨I277371, fun z => Subtype.ext (by simp [F277371]), fun s t z => Subtype.ext ?_, key, fun z => ?_⟩
  · simp only [F277371]; push_cast; ring
  · refine ⟨⟨z.val + 1, by have := z.property; simp; linarith⟩, by simp, fun h => ?_⟩
    rw [key] at h; simp at h
