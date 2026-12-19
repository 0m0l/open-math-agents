import OMAStatements.S_mo_262805

open OMA.S_mo_262805
open Complex

namespace OMA.P_mo_262805

noncomputable def rad (t : Circle) : ℝ :=
  Real.sqrt (2 + Real.sqrt (3 + 4 * (t : ℂ).re ^ 2))

theorem rad_pos (t : Circle) : 0 < rad t := by
  unfold rad
  positivity

theorem rad_eq (t : Circle) :
    rad t ^ 4 - 4 * rad t ^ 2 - 4 * (t : ℂ).re ^ 2 + 1 = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ 3 + 4 * (t : ℂ).re ^ 2 by positivity)
  have k : rad t ^ 2 = 2 + Real.sqrt (3 + 4 * (t : ℂ).re ^ 2) := by
    unfold rad
    exact Real.sq_sqrt (by positivity)
  calc
    rad t ^ 4 - 4 * rad t ^ 2 - 4 * (t : ℂ).re ^ 2 + 1 =
        (rad t ^ 2 - 2) ^ 2 - (3 + 4 * (t : ℂ).re ^ 2) := by ring
    _ = 0 := by rw [k]; nlinarith

noncomputable def curve (t : Circle) : ℂ := (rad t : ℂ) * (t : ℂ)

theorem norm_curve (t : Circle) : ‖curve t‖ = rad t := by
  simp [curve, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rad_pos t)]

theorem curve_ne (t : Circle) : curve t ≠ 0 := by
  intro h
  have hh := norm_curve t
  rw [h, norm_zero] at hh
  linarith [rad_pos t]

theorem curve_cont : Continuous curve := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  unfold curve rad
  fun_prop

theorem curve_inj : Function.Injective curve := by
  intro t u h
  have hh : rad t = rad u := by simpa only [norm_curve] using congrArg norm h
  apply Circle.ext
  have hne : (rad u : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (rad_pos u))
  apply mul_left_cancel₀ hne
  simpa only [curve, hh] using h

noncomputable def H (z : ℂ) : ℂ := z + 4 * z⁻¹ + (z⁻¹)^3

theorem H_real (t : Circle) : (H (curve t)).im = 0 := by
  have hn : normSq (curve t) = rad t ^ 2 := by
    rw [normSq_eq_norm_sq, norm_curve]
  have hr := ne_of_gt (rad_pos t)
  have hre : (curve t).re = rad t * (t : ℂ).re := by
    simp [curve, mul_re]
  have him : (curve t).im = rad t * (t : ℂ).im := by
    simp [curve, mul_im]
  have hir : (curve t)⁻¹.re = (t : ℂ).re / rad t := by
    rw [inv_re, hn, hre]
    field_simp
  have hii : (curve t)⁻¹.im = -(t : ℂ).im / rad t := by
    rw [inv_im, hn, him]
    field_simp
  have hu := Circle.normSq_coe t
  rw [normSq_apply] at hu
  have he : rad t ^ 4 - 4 * rad t ^ 2 - 3 * (t : ℂ).re ^ 2 + (t : ℂ).im ^ 2 = 0 := by
    nlinarith [rad_eq t]
  calc
    (H (curve t)).im =
        (t : ℂ).im * (rad t ^ 4 - 4 * rad t ^ 2 - 3 * (t : ℂ).re ^ 2 +
          (t : ℂ).im ^ 2) / rad t ^ 3 := by
      norm_num [H, pow_succ, add_im, mul_im, mul_re, hir, hii, him]
      field_simp
      <;> ring
    _ = 0 := by rw [he]; simp

def coeff (j : ℤ) : ℝ :=
  if j = 2 then 1 else if j = 0 then 8 else if j = -2 then 18
  else if j = -4 then 8 else if j = -6 then 1 else 0

theorem L_eq (z : ℂ) (hz : z ≠ 0) : L 6 2 coeff z = H z ^ 2 := by
  have h : Finset.Icc (-6 : ℤ) 2 = {-6,-5,-4,-3,-2,-1,0,1,2} := by decide
  unfold L
  norm_num [h, coeff, H, zpow_neg, Finset.sum_insert]
  field_simp
  <;> ring

def ti : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr norm_I⟩

theorem norm_lt : ‖curve ti‖ < 2 := by
  rw [norm_curve]
  have h : rad ti ^ 2 = 2 + Real.sqrt 3 := by
    unfold rad
    change Real.sqrt (2 + Real.sqrt (3 + 4 * I.re ^ 2)) ^ 2 = _
    simp [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt 3)]
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  apply (sq_lt_sq₀ (rad_pos ti).le (by norm_num)).mp
  rw [h]
  nlinarith [rad_pos ti, Real.sqrt_nonneg 3]

theorem norm_gt : 2 < ‖curve 1‖ := by
  rw [norm_curve]
  have h : rad 1 ^ 2 = 2 + Real.sqrt 7 := by
    unfold rad
    norm_num [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt 7)]
  have hs : 2 < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  apply (sq_lt_sq₀ (by norm_num) (rad_pos 1).le).mp
  rw [h]
  nlinarith [rad_pos 1, Real.sqrt_nonneg 7]

end OMA.P_mo_262805

open OMA.P_mo_262805

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262805.main) := by
  intro h
  have hc : ∃ j ∈ Finset.Icc (-(6 : ℤ)) (2 : ℤ), j ≠ 0 ∧ coeff j ≠ 0 := by
    refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num [coeff]
  have hm := h 6 2 coeff hc curve curve_cont curve_inj
    (fun t => ⟨curve_ne t, by
      rw [L_eq _ (curve_ne t), pow_two, mul_im, H_real]
      ring⟩) 2 ⟨ti, 1, norm_lt, norm_gt⟩
  have h0 : 0 ∈ angles curve 2 := by
    exact ⟨⟨le_rfl, Real.pi_pos.le⟩, Or.inl rfl⟩
  have hp : Real.pi ∈ angles curve 2 := by
    exact ⟨⟨Real.pi_pos.le, le_rfl⟩, Or.inr (Or.inl rfl)⟩
  have he : val 6 2 coeff 2 0 = val 6 2 coeff 2 Real.pi := by
    unfold val
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.exp_pi_mul_I]
    rw [L_eq _ (by norm_num), L_eq _ (by norm_num)]
    norm_num [H]
  rcases hm with hm | hm
  · exact (ne_of_lt (hm h0 hp Real.pi_pos)) he
  · exact (ne_of_gt (hm h0 hp Real.pi_pos)) he
