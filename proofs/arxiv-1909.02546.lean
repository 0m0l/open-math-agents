import OMAStatements.S_arxiv_1909_02546

-- Problem: Yule's "nonsense correlation" solved: Part II
-- Upstream: formal-conjectures statements/arxiv-1909.02546.lean:0 (declaration OMA.S_arxiv_1909_02546.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1909_02546 MeasureTheory ProbabilityTheory

lemma son67_part2 (θ T : ℝ) (hθ : 0 < θ) (hT : 0 < T) :
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
        Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  have hv : (θ ^ 2 / T).toNNReal ≠ 0 := by
    intro h
    have := Real.toNNReal_eq_zero.mp h
    have : 0 < θ ^ 2 / T := by positivity
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv]
  set u := θ * T with hu
  have hup : 0 < u := by positivity
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hup
  have hth : 0 < Real.tanh u := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  set th := Real.tanh u with hthdef
  have hcoe : ((θ ^ 2 / T).toNNReal : ℝ) = θ ^ 2 / T := Real.coe_toNNReal _ (by positivity)
  have key : ∀ z : ℝ, gaussianPDFReal 0 (θ ^ 2 / T).toNNReal z • Real.exp (-(γf θ z T 0))
      = (√(2 * Real.pi * (θ ^ 2 / T)))⁻¹ * (Real.cosh u)⁻¹.sqrt *
        Real.exp (-(th / (2 * θ ^ 3)) * z ^ 2) := by
    intro z
    rw [gaussianPDFReal_def, hcoe]
    simp only [γf, smul_eq_mul, sub_zero, ← hu]
    have h1 : Real.exp (-((Real.log (Real.cosh u) + z ^ 2 / θ ^ 3 * (-u + th)) / 2))
        = (Real.cosh u)⁻¹.sqrt * Real.exp (z ^ 2 / θ ^ 3 * (u - th) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.log_inv, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    have h2 : Real.exp (-z ^ 2 / (2 * (θ ^ 2 / T))) * Real.exp (z ^ 2 / θ ^ 3 * (u - th) / 2)
        = Real.exp (-(th / (2 * θ ^ 3)) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [hu]
      field_simp
      ring
    rw [← h2]
    ring
  simp_rw [key]
  rw [integral_const_mul]
  have hb : 0 < th / (2 * θ ^ 3) := by positivity
  rw [integral_gaussian]
  have h3 : (√(2 * Real.pi * (θ ^ 2 / T)))⁻¹ * (Real.cosh u)⁻¹.sqrt *
      √(Real.pi / (th / (2 * θ ^ 3))) = Real.sqrt (θ * T / Real.sinh (θ * T)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [← hu, hthdef, Real.tanh_eq_sinh_div_cosh, hu]
    field_simp
  rw [← h3]

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  refine ⟨fun θ z T hθ => ?_, fun θ T hθ hT => son67_part2 θ T hθ hT⟩
  have ht : ∀ t, HasDerivAt (fun s => θ * (T - s)) (-θ) t := by
    intro t
    simpa using ((hasDerivAt_id t).const_sub T).const_mul θ
  have htanh0 : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    intro x
    have hc := Real.cosh_pos x
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
    have e : Real.tanh = Real.sinh / Real.cosh := by
      funext y; exact Real.tanh_eq_sinh_div_cosh y
    rw [e]
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]
    have := Real.cosh_sq x
    field_simp
  have htanh : ∀ t, HasDerivAt (fun s => Real.tanh (θ * (T - s)))
      (-θ * (1 - Real.tanh (θ * (T - t)) ^ 2)) t := by
    intro t
    have := (htanh0 (θ * (T - t))).comp t (ht t)
    exact this.congr_deriv (by ring)
  have hV : ∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t := by
    intro t
    have := (htanh t).const_mul θ
    unfold Vf
    exact this.congr_deriv (by ring)
  have hb : ∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t := by
    intro t
    have := (htanh t).const_mul (z / θ)
    unfold bf Vf
    refine this.congr_deriv ?_
    field_simp
    ring
  refine ⟨hV, hb, ?_, by simp [Vf], by simp [bf], by simp [γf]⟩
  intro t
  have hl : HasDerivAt (fun s => Real.log (Real.cosh (θ * (T - s))))
      (-θ * Real.tanh (θ * (T - t))) t := by
    have h1 := (Real.hasDerivAt_cosh (θ * (T - t))).comp t (ht t)
    have h2 := h1.log (Real.cosh_pos _).ne'
    refine h2.congr_deriv ?_
    simp only [Function.comp]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h3 := ((hl.add (((ht t).neg.add (htanh t)).const_mul (z ^ 2 / θ ^ 3))))
  have h4 := h3.div_const 2
  have h5 := h4.const_mul 2
  unfold γf
  refine h5.congr_deriv ?_
  unfold bf Vf
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring
