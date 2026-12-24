import OMAStatements.S_mo_432787

open OMA.S_mo_432787
open Complex Metric MeasureTheory Filter Topology InnerProductSpace

namespace OMA.P_mo_432787

lemma bound (z : ℂ) (hz : ‖z‖ ≤ 1 ∨ ‖z‖ = 2) :
    ((2 - z)⁻¹ : ℂ).re ≤ 1 := by
  rcases hz with hz | hz
  · have h := norm_sub_norm_le (2 : ℂ) z
    rw [Complex.norm_two] at h
    have hn : 1 ≤ ‖(2 : ℂ) - z‖ := by linarith
    have hi : ‖((2 - z)⁻¹ : ℂ)‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hn
    exact (Complex.re_le_norm _).trans hi
  · by_cases he : z = 2
    · simp [he]
    have hsq : z.re * z.re + z.im * z.im = 4 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm he))
    rw [Complex.inv_re, div_le_iff₀ hpos]
    simp only [Complex.sub_re, Complex.re_ofNat, one_mul, Complex.normSq_apply,
      Complex.sub_im, Complex.im_ofNat] at *
    have hre : z.re ≤ 2 := (Complex.re_le_norm z).trans_eq hz
    nlinarith

lemma radial (r θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * I)‖ = |r| := by
  simp [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]

lemma integrable (p r : ℝ) (hp : 0 < p) (hr : |r| ≤ 1 ∨ |r| = 2) :
    IntegrableOn (fun θ : ℝ => ‖Complex.exp ((2 - (r : ℂ) * Complex.exp (θ * I))⁻¹)‖ ^ p)
      (Set.Icc 0 (2 * Real.pi)) := by
  apply IntegrableOn.of_bound (measure_Icc_lt_top)
    (Measurable.aestronglyMeasurable (by fun_prop)) (Real.exp p)
  apply ae_of_all
  intro θ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_exp,
    ← Real.exp_mul, Real.exp_le_exp]
  have h := bound ((r : ℂ) * Complex.exp (θ * I)) (by rwa [radial])
  nlinarith

lemma no_majorant (p : ℝ) (hp : 0 < p) (h : ℂ → ℝ)
    (hh : HarmonicOnNhd h U) (hm : ∀ z ∈ U, ‖Complex.exp ((2 - z)⁻¹)‖ ^ p ≤ h z) : False := by
  let c : ℂ := (3/2 : ℝ)
  have hc : ‖c‖ = 3/2 := by norm_num [c, Complex.norm_real]
  have hcu : c ∈ U := by simp [U, hc]; norm_num
  have hn (z : ℂ) (hz : z ∈ U) : 0 ≤ h z :=
    (Real.rpow_nonneg (norm_nonneg _) _).trans (hm z hz)
  let t : ℝ := 4 + 24 * h c / p^3
  have hnc := hn c hcu
  have ht : 4 ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  have ht0 : 0 < t := by linarith
  let d : ℝ := t⁻¹
  have hd : 0 < d := inv_pos.mpr ht0
  have hd1 : d ≤ 1/4 := by
    dsimp [d]
    rw [one_div]
    exact (inv_le_inv₀ ht0 (by norm_num)).2 ht
  let R : ℝ := 1/2 - d/2
  let w : ℂ := ((2-d : ℝ) : ℂ)
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 1/2 := by dsimp [R]; linarith
  have hsub : closedBall c R ⊆ U := by
    intro z hz
    have hz' := mem_closedBall_iff_norm.mp hz
    have h₁ := norm_sub_norm_le c z
    rw [norm_sub_rev c z, hc] at h₁
    have h₂ := norm_sub_norm_le z c
    rw [hc] at h₂
    exact ⟨by linarith, by linarith⟩
  have hw : ‖w - c‖ = 1/2-d := by
    rw [show w - c = ((1/2-d : ℝ) : ℂ) by dsimp [w,c]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hwb : w ∈ ball c R := by
    rw [mem_ball_iff_norm, hw]
    dsimp [R]; linarith
  have hpo := (hh.mono hsub).circleAverage_poissonKernel_smul hwb
  have hsp : sphere c |R| ⊆ U := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall.trans hsub
  have hcont := hh.continuousOn.mono hsp
  have hne (z : ℂ) (hz : z ∈ sphere c |R|) : (z-c)-(w-c) ≠ 0 := by
    have hz' := mem_sphere_iff_norm.mp hz
    rw [abs_of_pos hR] at hz'
    intro he
    have he' := congrArg norm (sub_eq_zero.mp he)
    rw [hz', hw] at he'
    dsimp [R] at he'
    linarith
  have hker : ContinuousOn (poissonKernel c w) (sphere c |R|) := by
    unfold poissonKernel
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hne z hz))
  have hcmp : Real.circleAverage (poissonKernel c w • h) c R ≤
      Real.circleAverage ((4*t^2) • h) c R := by
    apply Real.circleAverage_mono (hker.smul hcont).circleIntegrable'
      (continuousOn_const.smul hcont).circleIntegrable'
    intro z hz
    have hz' := mem_sphere_iff_norm.mp hz
    rw [abs_of_pos hR] at hz'
    have hlow := norm_sub_norm_le (z-c) (w-c)
    rw [hz', hw] at hlow
    have hlow' : d/2 ≤ ‖(z-c)-(w-c)‖ := by dsimp [R] at hlow; linarith
    have hden : 0 < ‖(z-c)-(w-c)‖ ^ 2 := pow_pos (by linarith) _
    have htd : t*d = 1 := mul_inv_cancel₀ ht0.ne'
    have hk : poissonKernel c w z ≤ 4*t^2 := by
      rw [poissonKernel_def, hz', hw, div_le_iff₀ hden]
      have hl : (d/2)^2 ≤ ‖(z-c)-(w-c)‖ ^ 2 := by
        nlinarith [norm_nonneg ((z-c)-(w-c)), sq_nonneg (‖(z-c)-(w-c)‖-d/2)]
      have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*t^2 by positivity)
      have hsq : 4*t^2*(d/2)^2 = 1 := by calc
        _ = (t*d)^2 := by ring
        _ = 1 := by rw [htd]; norm_num
      rw [hsq] at hmul
      nlinarith [sq_nonneg (1/2-d)]
    exact mul_le_mul_of_nonneg_right hk (hn z (hsp hz))
  rw [hpo, Real.circleAverage_smul, smul_eq_mul,
    (hh.mono (show closedBall c |R| ⊆ U by rwa [abs_of_pos hR])).circleAverage_eq] at hcmp
  have hwu := hsub (ball_subset_closedBall hwb)
  have hwexp : ‖Complex.exp ((2 - w)⁻¹)‖ ^ p = Real.exp (t*p) := by
    rw [show (2:ℂ)-w = (d : ℂ) by dsimp [w]; push_cast; ring,
      ← Complex.ofReal_inv, Complex.norm_exp_ofReal, ← Real.exp_mul]
    simp [d]
  have hle := hm w hwu
  rw [hwexp] at hle
  have hex := Real.pow_div_factorial_le_exp (t*p) (show 0 ≤ t*p by positivity) 3
  norm_num at hex
  have hbig : 24 * h c < t * p^3 := by
    dsimp [t]
    have hpp : p^3 ≠ 0 := by positivity
    have H : 24 * h c / p^3 * p^3 = 24 * h c := div_mul_cancel₀ _ hpp
    nlinarith [show 0 < p^3 by positivity]
  have hfinal := mul_lt_mul_of_pos_right hbig (show 0 < t^2 by positivity)
  nlinarith [hle.trans hcmp]

end OMA.P_mo_432787

open OMA.P_mo_432787

theorem OMA.solution : type_of% @OMA.S_mo_432787.main := by
  intro p hp
  let G : ℂ → ℂ := fun z => Complex.exp ((2-z)⁻¹)
  have hd (z : ℂ) (hz : z ≠ 2) : DifferentiableAt ℂ G z := by
    dsimp [G]
    fun_prop (disch := exact sub_ne_zero.mpr hz.symm)
  have hne (z : ℂ) (hz : ‖z‖ < 2) : z ≠ 2 := by
    intro e
    simp [e, Complex.norm_two] at hz
  refine ⟨G, G, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (hd z (hne z hz.2)).differentiableWithinAt
  · intro z hz
    exact (hd z (hne z (by have := mem_ball_iff_norm.mp hz; simp at this; linarith))).differentiableWithinAt
  · exact fun z _ hz => (hd z hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (hd z (hne z (by have := mem_sphere_iff_norm.mp hz; simp at this; linarith))).continuousAt.continuousWithinAt
  · intro z hz
    exact (hd z (hne z (by have := mem_sphere_iff_norm.mp hz; simp at this; linarith))).continuousAt.continuousWithinAt
  · intro r hr
    exact integrable p r hp (by rcases hr with rfl | rfl <;> norm_num)
  · refine ⟨ball 0 2, G, isOpen_ball, ?_, ?_, ?_, ?_⟩
    · exact sphere_subset_ball (by norm_num)
    · intro z hz
      exact (hd z (hne z (by simpa using mem_ball_iff_norm.mp hz))).differentiableWithinAt
    · intro z _; rfl
    · intro z _; rfl
  · refine ⟨(2 * Real.pi) * Real.exp p, ?_⟩
    intro r hr hr'
    have hi := integrable p r hp (Or.inl (by rw [abs_of_pos hr]; exact hr'.le))
    have hpos : 0 ≤ 2 * Real.pi := by positivity
    rw [← Set.uIcc_of_le hpos] at hi
    calc
      _ ≤ ∫ θ in (0:ℝ)..(2*Real.pi), Real.exp p := by
        apply intervalIntegral.integral_mono_on hpos hi.intervalIntegrable intervalIntegrable_const
        intro θ _
        rw [Complex.norm_exp, ← Real.exp_mul, Real.exp_le_exp]
        have h := bound ((r:ℂ)*Complex.exp (θ*I)) (Or.inl (by rw [radial, abs_of_pos hr]; exact hr'.le))
        nlinarith
      _ = _ := by rw [intervalIntegral.integral_const]; simp
  · rintro ⟨h, hh, hm⟩
    exact no_majorant p hp h hh hm
