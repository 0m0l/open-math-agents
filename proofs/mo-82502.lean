import OMAStatements.S_mo_82502
import Mathlib
-- Credit: @pankajarm

namespace OMA.X82502

open OMA.S_mo_82502

theorem rad_pos (t : ℝ) : 0 < rad t := Real.sqrt_pos.2 (by positivity)

theorem rad_sq (t : ℝ) : rad t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem t_add_rad_pos (t : ℝ) : 0 < t + rad t := by
  have h1 := rad_sq t
  have h2 := rad_pos t
  nlinarith [sq_nonneg (t - rad t), sq_abs t, abs_nonneg t, le_abs_self t, neg_abs_le t]

theorem hasDerivAt_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := h.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have h1 := rad_pos t
  unfold rad at *
  field_simp

theorem hasDerivAt_ash (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have h : HasDerivAt (fun y => Real.log (y + rad y)) ((1 + t / rad t) / (t + rad t)) t :=
    ((hasDerivAt_id' t).add (hasDerivAt_rad t)).log (t_add_rad_pos t).ne'
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := t_add_rad_pos t
  field_simp
  ring

theorem hasDerivAt_f (t : ℝ) : HasDerivAt f (ash t) t := by
  have h : HasDerivAt (fun y => y * ash y - rad y) (1 * ash t + t * (1 / rad t) - t / rad t) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_ash t)).sub (hasDerivAt_rad t)
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  field_simp
  ring

theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (rad t) t := by
  have h : HasDerivAt (fun y => (y * rad y + ash y) / 2)
      ((1 * rad t + t * (t / rad t) + 1 / rad t) / 2) t :=
    (((hasDerivAt_id' t).mul (hasDerivAt_rad t)).add (hasDerivAt_ash t)).div_const 2
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := rad_sq t
  field_simp
  nlinarith

theorem hasDerivAt_vel (r s c b t : ℝ) (hc : 0 < c) :
    HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have hl : HasDerivAt (fun y : ℝ => b + c * y) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add b
  have h1 := (hasDerivAt_ash (b + c * t)).comp t hl
  have h2 := (hasDerivAt_rad (b + c * t)).comp t hl
  have h : HasDerivAt (fun y => (r * ash (b + c * y) + s * rad (b + c * y)) / c)
      ((r * (1 / rad (b + c * t) * c) + s * ((b + c * t) / rad (b + c * t) * c)) / c) t :=
    ((h1.const_mul r).add (h2.const_mul s)).div_const c
  refine h.congr_deriv ?_
  have := rad_pos (b + c * t)
  simp only [acc]
  field_simp

theorem hasDerivAt_pos (r s c b t : ℝ) (hc : 0 < c) :
    HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have hl : HasDerivAt (fun y : ℝ => b + c * y) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add b
  have h1 := (hasDerivAt_f (b + c * t)).comp t hl
  have h2 := (hasDerivAt_g (b + c * t)).comp t hl
  have h : HasDerivAt (fun y => (r * f (b + c * y) + s * g (b + c * y)) / c ^ 2)
      ((r * (ash (b + c * t) * c) + s * (rad (b + c * t) * c)) / c ^ 2) t :=
    ((h1.const_mul r).add (h2.const_mul s)).div_const (c ^ 2)
  refine h.congr_deriv ?_
  simp only [vel]
  field_simp

end OMA.X82502

open OMA.S_mo_82502 in
theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have hv : ∀ y ∈ Set.Icc 0 T, v y = v₀ + vel r s c b y - vel r s c b 0 := by
      refine eq_of_has_deriv_right_eq (f' := fun t => acc r s c b t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        exact (hd t (Set.Ico_subset_Icc_self ht)).2.hasDerivWithinAt
      · intro t _
        have := (OMA.X82502.hasDerivAt_vel r s c b t hc)
        exact (((this.const_add v₀).sub_const (vel r s c b 0))).hasDerivWithinAt
      · intro t ht
        exact (hd t ht).2.continuousAt.continuousWithinAt
      · intro t _
        exact ((((OMA.X82502.hasDerivAt_vel r s c b t hc).const_add v₀).sub_const
          (vel r s c b 0))).continuousAt.continuousWithinAt
      · simp [hv0]
    have hx : ∀ y ∈ Set.Icc 0 T,
        x y = x₀ + (v₀ - vel r s c b 0) * y + pos r s c b y - pos r s c b 0 := by
      refine eq_of_has_deriv_right_eq (f' := fun t => v t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        exact (hd t (Set.Ico_subset_Icc_self ht)).1.hasDerivWithinAt
      · intro t ht
        have h := ((((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
          (OMA.X82502.hasDerivAt_pos r s c b t hc)).sub_const (pos r s c b 0)
        rw [hv t (Set.Ico_subset_Icc_self ht)]
        refine h.hasDerivWithinAt.congr_deriv ?_
        simp; ring
      · intro t ht
        exact (hd t ht).1.continuousAt.continuousWithinAt
      · intro t _
        exact (((((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
          (OMA.X82502.hasDerivAt_pos r s c b t hc)).sub_const
            (pos r s c b 0)).continuousAt.continuousWithinAt
      · simp [hx0]
    have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_refl T⟩
    refine ⟨?_, ?_⟩
    · rw [← hvT, hv T hTm]
    · rw [← hxT, hx T hTm]
  · rintro ⟨h1, h2⟩
    refine ⟨fun y => x₀ + (v₀ - vel r s c b 0) * y + pos r s c b y - pos r s c b 0,
      fun y => v₀ + vel r s c b y - vel r s c b 0, by simp, by simp, by rw [h2], by rw [h1],
      fun t _ => ⟨?_, ?_⟩⟩
    · have h := ((((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
        (OMA.X82502.hasDerivAt_pos r s c b t hc)).sub_const (pos r s c b 0)
      refine h.congr_deriv ?_
      simp; ring
    · exact ((OMA.X82502.hasDerivAt_vel r s c b t hc).const_add v₀).sub_const _
