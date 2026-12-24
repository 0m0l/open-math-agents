import OMAStatements.S_mo_154710

-- Problem: mo-154710
-- Statement: statements/mo-154710.lean (declaration OMA.S_mo_154710.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open MeasureTheory Set

def Om : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}

lemma Om_open : IsOpen Om := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
    isOpen_lt continuous_snd (by fun_prop)
  exact h1.inter (h2.inter h3)

lemma Om_conn : IsConnected Om := by
  have hc : IsConnected (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1) := isConnected_Ioi.prod (isConnected_Ioo (by norm_num))
  have himg := hc.image (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) (by fun_prop)
  convert himg using 1
  ext ⟨x, y⟩
  simp only [Om, mem_setOf_eq, mem_image, mem_prod, mem_Ioi, mem_Ioo, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hx, hy, hy2⟩
    refine ⟨x, y * Real.exp (2 * x), ⟨hx, by positivity, ?_⟩, rfl, ?_⟩
    · have h := mul_lt_mul_of_pos_right hy2 (Real.exp_pos (2 * x))
      have e1 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
      rw [e1] at h; exact h
    · have e1 : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [← Real.exp_add]; simp
      calc y * Real.exp (2 * x) * Real.exp (-2 * x) = y * (Real.exp (2 * x) * Real.exp (-2 * x)) := by ring
        _ = y := by rw [e1]; ring
  · rintro ⟨a, b, ⟨ha, hb, hb1⟩, rfl, rfl⟩
    refine ⟨ha, by positivity, ?_⟩
    simpa using mul_lt_mul_of_pos_right hb1 (Real.exp_pos (-2 * a))

lemma Om_lint (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ p in Om, F p.1 = ∫⁻ x in Ioi (0:ℝ), F x * ENNReal.ofReal (Real.exp (-2 * x)) := by
  have hm : MeasurableSet Om := Om_open.measurableSet
  rw [← lintegral_indicator hm, Measure.volume_eq_prod, lintegral_prod _ (by
    exact (hF.comp measurable_fst |>.indicator hm).aemeasurable)]
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    have : ∀ y, Om.indicator (fun p : ℝ × ℝ => F p.1) (x, y) = (Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => F x) y := by
      intro y
      classical
      by_cases h : y ∈ Ioo 0 (Real.exp (-2 * x))
      · have : (x, y) ∈ Om := ⟨hx, h.1, h.2⟩
        rw [indicator_of_mem this, indicator_of_mem h]
      · have : (x, y) ∉ Om := fun hh => h ⟨hh.2.1, hh.2.2⟩
        rw [indicator_of_notMem this, indicator_of_notMem h]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ioo]
    simp [mul_comm]
  · rw [indicator_of_notMem (by simpa using hx)]
    simp [Om, indicator, hx]

lemma Om_fin : (volume : Measure (ℝ × ℝ)).restrict Om univ ≠ ⊤ := by
  have := Om_lint (fun _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at this
  rw [Measure.restrict_apply_univ, this]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi (0:ℝ) (by norm_num : (0:ℝ) < 2)
  have h2 := hi.2
  have h3 : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-2 * x)) =
      ∫⁻ x in Ioi (0:ℝ), ‖Real.exp (-2 * x)‖ₑ :=
    lintegral_congr fun x => (Real.enorm_eq_ofReal (Real.exp_pos _).le).symm
  rw [h3]
  exact h2.ne

lemma Om_memLp : MemLp (fun p : ℝ × ℝ => p.2 * Real.exp p.1) 2 ((volume : Measure (ℝ × ℝ)).restrict Om) := by
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict Om) := ⟨lt_top_iff_ne_top.2 Om_fin⟩
  refine MemLp.of_bound (by fun_prop) 1 (ae_restrict_of_forall_mem Om_open.measurableSet fun p hp => ?_)
  obtain ⟨h1, h2, h3⟩ := hp
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h := mul_lt_mul_of_pos_right h3 (Real.exp_pos p.1)
  have e1 : Real.exp (-2 * p.1) * Real.exp p.1 = Real.exp (-p.1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1] at h
  have : Real.exp (-p.1) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  linarith

lemma d1 (c x : ℝ) : iteratedDeriv 2 (fun t : ℝ => c * Real.exp t) x = c * Real.exp x := by
  have h : deriv (fun t : ℝ => c * Real.exp t) = fun t => c * Real.exp t := by
    funext t; simp
  simp [iteratedDeriv_succ, h]

lemma d2 (c x : ℝ) : iteratedDeriv 2 (fun t : ℝ => t * Real.exp c) x = 0 := by
  have h : deriv (fun t : ℝ => t * Real.exp c) = fun t => Real.exp c := by
    funext t; simp
  simp [iteratedDeriv_succ, h]

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨Om, fun p => p.2 * Real.exp p.1, Om_open, Om_conn, ?_, Om_memLp, ?_, ?_⟩
  · exact contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
  · show MemLp (fun p : ℝ × ℝ => iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 +
        iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2) 2 _
    simp only [d1, d2, add_zero]
    exact Om_memLp
  · show ¬ MemLp (fun p : ℝ × ℝ => deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2) 2 _
    have e : (fun p : ℝ × ℝ => deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2)
        = fun p => Real.exp p.1 := by
      funext p; simp
    rw [e]
    intro h
    have h1 := h.integrable_sq.lintegral_lt_top
    have h2 := Om_lint (fun x => ENNReal.ofReal (Real.exp x ^ 2)) (by fun_prop)
    have h3 : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ 2) * ENNReal.ofReal (Real.exp (-2 * x)) = 1 := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : Real.exp x ^ 2 * Real.exp (-2 * x) = 1 := by
        have e0 : x + x + -2 * x = 0 := by ring
        rw [sq, ← Real.exp_add, ← Real.exp_add, e0, Real.exp_zero]
      rw [this]; simp
    simp_rw [h3] at h2
    rw [h2] at h1
    simp at h1
