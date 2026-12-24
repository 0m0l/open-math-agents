import OMAStatements.S_mo_210067

open OMA.S_mo_210067
open scoped Manifold ContDiff
open Set

theorem OMA.solution : type_of% @OMA.S_mo_210067.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    apply ContDiff.contMDiff
    unfold OMA.S_mo_210067.translate
    fun_prop
  · exact Complex.imCLM.contDiff.contMDiff
  · intro z
    simp [OMA.S_mo_210067.translate, Complex.add_im]
  · intro E _ _ Y _ _ _ f hf he
    let P : AddSubgroup ℝ :=
      { carrier := {r | ∀ z : ℂ, f (z + (r : ℂ)) = f z}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb z
          change ∀ z : ℂ, f (z + (a : ℂ)) = f z at ha
          change ∀ z : ℂ, f (z + (b : ℂ)) = f z at hb
          change f (z + ((a+b : ℝ) : ℂ)) = f z
          rw [Complex.ofReal_add, ← add_assoc, hb, ha]
        neg_mem' := by
          intro a ha z
          change ∀ z : ℂ, f (z + (a : ℂ)) = f z at ha
          change f (z + ((-a : ℝ) : ℂ)) = f z
          have h := ha (z - (a : ℂ))
          rw [sub_add_cancel] at h
          simpa [sub_eq_add_neg] using h.symm }
    have hPc : IsClosed (P : Set ℝ) := by
      change IsClosed {r : ℝ | ∀ z : ℂ, f (z + (r : ℂ)) = f z}
      rw [show {r : ℝ | ∀ z : ℂ, f (z + (r : ℂ)) = f z} =
        ⋂ z : ℂ, {r : ℝ | f (z + (r : ℂ)) = f z} by ext; simp]
      apply isClosed_iInter
      intro z
      exact isClosed_eq (hf.continuous.comp (continuous_const.add Complex.continuous_ofReal))
        continuous_const
    have hsub : AddSubgroup.closure {Real.sqrt 2, 1} ≤ P := by
      rw [AddSubgroup.closure_le]
      rw [pair_subset_iff]
      exact ⟨fun z => (he z).2, fun z => (he z).1⟩
    have hd : Dense (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
    have hp (r : ℝ) : r ∈ P := by
      apply (closure_minimal hsub hPc)
      rw [hd.closure_eq]
      trivial
    let j : ℝ → ℂ := fun t => (t : ℂ) * Complex.I
    have hj : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ)) ∞ j := by
      apply ContDiff.contMDiff
      exact Complex.ofRealCLM.contDiff.mul contDiff_const
    have hji (t : ℝ) : Complex.im (j t) = t := by simp [j, Complex.mul_im]
    refine ⟨f ∘ j, ⟨hf.comp hj, ?_⟩, ?_⟩
    · funext z
      have h := hp z.re
      change ∀ w : ℂ, f (w + (z.re : ℂ)) = f w at h
      have hz : j z.im + (z.re : ℂ) = z := by
        apply Complex.ext <;> simp [j, Complex.mul_re, Complex.mul_im]
      simpa only [Function.comp_apply, hz] using h (j z.im)
    · intro g hg
      funext t
      have h := congrFun hg.2 (j t)
      simpa [hji] using h.symm
  · intro E _ _ Y _ _ _ e h
    let F : ℂ → Y := e ∘ Complex.im
    let c := extChartAt (𝓘(ℂ, E)) (e 0)
    let U : Set ℂ := F ⁻¹' c.source
    have hU : IsOpen U := (isOpen_extChartAt_source (e 0)).preimage h.continuous
    have h0 : (0 : ℂ) ∈ U := by
      change e ((0 : ℂ).im) ∈ c.source
      simpa [c] using (mem_extChartAt_source (I := 𝓘(ℂ, E)) (e 0))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    let G : ℂ → E := c ∘ F
    have hdiff (z : ℂ) (hz : z ∈ Metric.ball 0 r) : DifferentiableAt ℂ G z := by
      have hz' : F z ∈ (chartAt E (e 0)).source := by
        simpa only [U, mem_preimage, c, extChartAt_source] using hball hz
      exact ((contMDiffAt_iff_target_of_mem_source hz').mp (h z)).2.contDiffAt.differentiableAt
        (by norm_num)
    have hder (z : ℂ) (hz : z ∈ Metric.ball 0 r) : deriv G z = 0 := by
      let p : ℝ → ℂ := fun t => (t : ℂ) + z
      have hp0 : p 0 = z := by simp [p]
      have hp : HasDerivAt p 1 0 := by
        have hh : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
          exact Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
        exact hh.add_const z
      have hg := (hdiff z hz).hasFDerivAt.restrictScalars ℝ
      have hh := hg.comp_hasDerivAt_of_eq 0 hp hp0.symm
      have hc : G ∘ p = fun _ : ℝ => G z := by
        funext t
        simp [G, F, p, Complex.add_im]
      rw [hc] at hh
      have hzero := hh.deriv
      rw [deriv_const] at hzero
      exact hzero.symm
    let w : ℂ := ((r / 2 : ℝ) : ℂ) * Complex.I
    have hw : w ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ < r
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
      linarith
    have hb0 : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    have heq : G 0 = G w :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
        (fun z hz => (hdiff z hz).differentiableWithinAt) hder hb0 hw
    have hFw : F 0 = F w := c.injOn (hball hb0) (hball hw) heq
    have hfim : (0 : ℂ).im = w.im := e.injective hFw
    simp [w, Complex.mul_im] at hfim
    linarith
