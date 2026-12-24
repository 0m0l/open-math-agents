import OMAStatements.S_mo_280055
import Mathlib

-- ID: mo-280055
-- UTC: 2026-12-22T15:45:43Z
-- SHA: b224b0cd48cdef9866c1e2e3203472ee06c0f50f
-- Model: GPT-6

open Real MeasureTheory Set Filter

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_280055.main := by
  intro a ha
  have hp := Real.pi_pos
  let d (p : ℤ × ℤ) := (p.1 : ℝ)^2 + (p.2 : ℝ)^2
  have hd (p) : 0 ≤ d p := by unfold d; positivity
  let L (p : ℤ × ℤ) := ((a^2 + d p) ^ (3/2 : ℝ))⁻¹
  let R (p : ℤ × ℤ) := exp (-(2 * π * a * √(d p)))
  have sl : Summable L := by
    have H := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
      (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num))
    apply H.of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with p h
    let v := (finTwoArrowEquiv ℤ).symm p
    have hv : v ≠ 0 := by
      intro he
      apply h
      exact Prod.ext (congrFun he 0) (congrFun he 1)
    have hvp := norm_pos_iff.mpr hv
    have he : ‖v‖^2 ≤ d p := by
      change ‖![p.1,p.2]‖^2 ≤ _
      rw [EisensteinSeries.norm_eq_max_natAbs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, 
        Nat.cast_max, d]
      have castAbs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
      rw [castAbs, castAbs]
      rcases le_total |(p.1 : ℝ)| |(p.2 : ℝ)| with h'|h'
      · rw [max_eq_right h', sq_abs]; nlinarith [sq_nonneg (p.1 : ℝ)]
      · rw [max_eq_left h', sq_abs]; nlinarith [sq_nonneg (p.2 : ℝ)]
    change ‖L p‖ ≤ ‖v‖ ^ (-(3:ℝ))
    have hdp := hd p
    unfold L
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hvp.le]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    calc
      ‖v‖ ^ (3:ℝ) = (‖v‖ ^ 2) ^ (3/2:ℝ) := by
        rw [← Real.rpow_natCast_mul hvp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  have sex (c : ℝ) (hc : 0 < c) : Summable fun n : ℤ => exp (-c * |(n : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have sr : Summable R := by
    have h := sex (π*a) (by positivity)
    apply (h.mul_of_nonneg h (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)).of_nonneg_of_le
      (fun p => (exp_pos _).le)
    intro p
    rw [← exp_add, exp_le_exp]
    have h1 : |(p.1 : ℝ)| ≤ √(d p) := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : |(p.2 : ℝ)| ≤ √(d p) := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_pos hp ha).le]
  simp only [add_assoc]
  refine ⟨sl, sr, ?_⟩
  let F (p : ℤ × ℤ) (x : ℝ) := x^2 * exp (-(π*(a^2+d p))*x^2)
  let G (p : ℤ × ℤ) (x : ℝ) := exp (-π * (a^2*x^2 + d p / x^2))
  have fi (p) : IntegrableOn (F p) (Ioi 0) := by
    have := hd p
    simpa [F, Real.rpow_two] using integrableOn_rpow_mul_exp_neg_mul_sq
      (b := π*(a^2+d p)) (by positivity) (s := 2) (by norm_num)
  have fe (p) : ∫ x in Ioi 0, F p x = (1/(4*π)) * L p := by
    have := hd p
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2)
      (b := π*(a^2+d p)) (by norm_num) (by norm_num) (by positivity)
    simp only [Real.rpow_two] at h
    unfold F L
    rw [h, show (2+1:ℝ)/2 = 1/2+1 by ring, Gamma_add_one (by norm_num), Gamma_one_half_eq,
      show (-(2+1):ℝ)/2 = -(3/2) by ring, rpow_neg (by positivity),
      mul_rpow hp.le (by positivity), show (3/2:ℝ) = 1/2+1 by ring,
      rpow_add hp, rpow_one, ← sqrt_eq_rpow]
    have hsp := sqrt_pos_of_pos hp
    field_simp
    ring
  have gi (p) : IntegrableOn (G p) (Ioi 0) := by
    refine (integrable_exp_neg_mul_sq (b := π*a^2) (by positivity)).integrableOn.mono'
      (by unfold G; fun_prop) (Eventually.of_forall fun x => ?_)
    unfold G
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    nlinarith [mul_nonneg hp.le (div_nonneg (hd p) (sq_nonneg x))]
  have ge (p) : ∫ x in Ioi 0, G p x = (1/(2*a)) * R p := by
    have root : √(π / (π*a^2)) = 1/a := by
      rw [show π / (π*a^2) = (1/a)^2 by field_simp, sqrt_sq (by positivity)]
    rcases (hd p).eq_or_lt with h|h
    · simp only [G, R, ← h, zero_div, add_zero, sqrt_zero, mul_zero, neg_zero, exp_zero]
      simp_rw [← mul_assoc, neg_mul π (a^2)]
      rw [integral_gaussian_Ioi, root]
      ring
    let c := √(d p) / a
    have hc : 0 < c := by unfold c; positivity
    have hca : c*a = √(d p) := div_mul_cancel₀ _ ha.ne'
    have hcd : c^2*a^2 = d p := by rw [← mul_pow, hca, sq_sqrt h.le]
    let u (x : ℝ) := c/x
    let v (x : ℝ) := x-u x
    have du (x) (hx : x ∈ Ioi (0:ℝ)) : HasDerivWithinAt u (-(c/x^2)) (Ioi 0) x := by
      change 0 < x at hx
      simpa [u, neg_div] using! ((hasDerivAt_const x c).div (hasDerivAt_id' x) hx.ne').hasDerivWithinAt
        (s := Ioi 0)
    have mu : AntitoneOn u (Ioi 0) := fun x hx y _ hxy => div_le_div_of_nonneg_left hc.le hx hxy
    have uu (x) (hx : 0 < x) : u (u x) = x := by unfold u; field_simp
    have iu : u '' Ioi 0 = Ioi 0 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact div_pos hc hy
      · intro hx
        exact ⟨u x, div_pos hc hx, uu x hx⟩
    have iv : v '' Ioi 0 = univ := by
      apply eq_univ_of_forall
      intro y
      let z := √(y^2+4*c)
      have hz : z^2 = y^2+4*c := sq_sqrt (by positivity)
      have hz' : 0 ≤ z := sqrt_nonneg _
      have hx : 0 < (y+z)/2 := by nlinarith
      refine ⟨(y+z)/2, hx, ?_⟩
      unfold v u
      have hn := hx.ne'
      rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hn]
      nlinarith
    have dv (x) (hx : x ∈ Ioi (0:ℝ)) :
        HasDerivWithinAt v (1+c/x^2) (Ioi 0) x := by
      simpa [v] using! ((hasDerivAt_id' x).hasDerivWithinAt.sub (du x hx))
    have mv : MonotoneOn v (Ioi 0) := fun x hx y hy hxy => sub_le_sub hxy (mu hx hy hxy)
    have ug (x : ℝ) (hx : 0 < x) : G p (u x) = G p x := by
      unfold G u
      congr 2
      rw [← hcd]
      field_simp
      ring
    have vg (x : ℝ) (hx : 0 < x) :
        exp (-(π*a^2)*(v x)^2) * R p = G p x := by
      unfold R G v u
      rw [← exp_add]
      congr 1
      rw [← hca, ← hcd]
      field_simp
      ring
    have U := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi du mu (G p)
    have I := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi du mu (G p)
    rw [iu] at U I
    simp only [neg_neg, smul_eq_mul] at U I
    have V := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi dv mv
      (fun y => exp (-(π*a^2)*y^2) * R p)
    rw [iv, setIntegral_univ, integral_mul_const, integral_gaussian, root] at V
    have V' : 1/a * R p = (∫ x in Ioi 0, G p x) + ∫ x in Ioi 0, G p x := by
      rw [V]
      conv_rhs => rhs; rw [U]
      rw [← integral_add (gi p) (I.mp (gi p))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [smul_eq_mul, vg x hx, ug x hx]
      ring
    rw [show 1/(2*a) * R p = (1/a * R p)/2 by ring, V']
    ring
  have gs (c : ℝ) (hc : 0 < c) : Summable fun n : ℤ => exp (-c * (n:ℝ)^2) := by
    apply (sex c hc).of_nonneg_of_le (fun _ => (exp_pos _).le)
    intro n
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    have h : |n| ≤ n^2 := by
      rcases le_total n 0 with hn|hn
      · rw [abs_of_nonpos hn]; nlinarith
      · rw [abs_of_nonneg hn]; nlinarith
    exact_mod_cast h
  have eq (x : ℝ) (hx : 0 < x) : ∑' p, F p x = ∑' p, G p x := by
    let f (n : ℤ) := exp (-π * x^2 * (n:ℝ)^2)
    let g (n : ℤ) := exp (-π / x^2 * (n:ℝ)^2)
    have sf : Summable f := by simpa [f, neg_mul] using gs (π*x^2) (by positivity)
    have sg : Summable g := by simpa [g, neg_div] using gs (π/x^2) (by positivity)
    have T : (∑' n, f n) = 1/x * ∑' n, g n := by
      have t := Real.tsum_exp_neg_mul_int_sq (a := x^2) (by positivity)
      rw [← sqrt_eq_rpow, sqrt_sq hx.le] at t
      exact t
    have lf (p : ℤ × ℤ) : F p x = (x^2 * exp (-π*a^2*x^2)) * (f p.1 * f p.2) := by
      unfold F d f
      rw [mul_assoc, ← exp_add, ← exp_add]
      congr 2
      ring
    have rg (p : ℤ × ℤ) : G p x = exp (-π*a^2*x^2) * (g p.1 * g p.2) := by
      unfold G d g
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    simp_rw [lf, rg]
    rw [tsum_mul_left, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm sf.norm sf.norm,
      ← tsum_mul_tsum_of_summable_norm sg.norm sg.norm, T]
    field_simp
  have fs : Summable fun p => ∫ x in Ioi 0, ‖F p x‖ := by
    have fn (p x) : ‖F p x‖ = F p x := Real.norm_of_nonneg (by unfold F; positivity)
    simp_rw [fn, fe]
    exact sl.mul_left _
  have gr : Summable fun p => ∫ x in Ioi 0, ‖G p x‖ := by
    have gn (p x) : ‖G p x‖ = G p x := Real.norm_of_nonneg (by unfold G; positivity)
    simp_rw [gn, ge]
    exact sr.mul_left _
  have h : (∑' p, ∫ x in Ioi 0, F p x) = ∑' p, ∫ x in Ioi 0, G p x := by
    rw [integral_tsum_of_summable_integral_norm fi fs,
      integral_tsum_of_summable_integral_norm gi gr]
    exact setIntegral_congr_fun measurableSet_Ioi eq
  simp_rw [fe, ge] at h
  rw [tsum_mul_left, tsum_mul_left] at h
  change (∑' p, L p) = (2 * π / a) * ∑' p, R p
  field_simp at h ⊢
  linarith
