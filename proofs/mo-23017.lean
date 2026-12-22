import OMAStatements.S_mo_23017

open OMA.S_mo_23017

namespace OMA.P_mo_23017

noncomputable def r1 (t : ℝ) : V := ![Real.cos t, Real.sin t, 1]
noncomputable def d1 (t : ℝ) : V := ![-Real.sin t, Real.cos t, 0]
noncomputable def r2 (t : ℝ) : V := ![Real.cos t, Real.sin t, t]
noncomputable def d2 (t : ℝ) : V := ![-Real.sin t, Real.cos t, 1]
noncomputable def dd (t : ℝ) : V := ![-Real.cos t, -Real.sin t, 0]

lemma hr1 (t : ℝ) : HasDerivAt r1 (d1 t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [r1, d1] using Real.hasDerivAt_cos t
  · simpa [r1, d1] using Real.hasDerivAt_sin t
  · simpa [r1, d1] using hasDerivAt_const t (1:ℝ)

lemma hd1 (t : ℝ) : HasDerivAt d1 (dd t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun x => -Real.sin x) (-Real.cos t) t
    exact (Real.hasDerivAt_sin t).neg
  · simpa [d1, dd] using Real.hasDerivAt_cos t
  · simpa [d1, dd] using hasDerivAt_const t (0:ℝ)

lemma hr2 (t : ℝ) : HasDerivAt r2 (d2 t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [r2, d2] using Real.hasDerivAt_cos t
  · simpa [r2, d2] using Real.hasDerivAt_sin t
  · simpa [r2, d2] using hasDerivAt_id' t

lemma hd2 (t : ℝ) : HasDerivAt d2 (dd t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun x => -Real.sin x) (-Real.cos t) t
    exact (Real.hasDerivAt_sin t).neg
  · simpa [d2, dd] using Real.hasDerivAt_cos t
  · simpa [d2, dd] using hasDerivAt_const t (1:ℝ)

lemma der1 : deriv r1 = d1 := funext fun t => (hr1 t).deriv
lemma der2 : deriv r2 = d2 := funext fun t => (hr2 t).deriv
lemma dder1 : deriv d1 = dd := funext fun t => (hd1 t).deriv
lemma dder2 : deriv d2 = dd := funext fun t => (hd2 t).deriv

lemma cd1 : ContDiff ℝ 2 r1 := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [r1] <;> fun_prop

lemma cd2 : ContDiff ℝ 2 r2 := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [r2] <;> fun_prop

end OMA.P_mo_23017

open OMA.P_mo_23017 in
theorem OMA.solution : type_of% @OMA.S_mo_23017.main := by
  refine ⟨⟨1/4, 3/4, r1, by norm_num, by norm_num, by norm_num, cd1, ?_, ?_, ?_, ?_⟩,
    ⟨r2, cd2, ?_, ?_, ?_, ?_⟩⟩
  · intro t
    simp only [quad, r1]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  · intro t h
    rw [der1] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [d1] at h0 h1
    have := Real.sin_sq_add_cos_sq t
    rw [h0, h1] at this
    norm_num at this
  · intro t
    rw [der1]
    refine ⟨1/4, 0, ?_⟩
    ext i
    fin_cases i <;> simp [normal, d1, r1]
  · intro h
    obtain ⟨k, l, hkl⟩ := h 0
    rw [der1, dder1] at hkl
    have h0 := congrFun hkl 0
    have h2 := congrFun hkl 2
    simp [normal, d1, r1, dd] at h0 h2
    linarith
  · intro t
    simp [quad, r2]
  · intro t h
    rw [der2] at h
    have h2 := congrFun h 2
    simp [d2] at h2
  · intro t
    rw [der2, dder2]
    refine ⟨0, -1, ?_⟩
    ext i
    fin_cases i <;> simp [normal, r2, dd]
  · intro t h
    obtain ⟨k, l, hkl⟩ := h
    rw [der2] at hkl
    have h0 := congrFun hkl 0
    have h1 := congrFun hkl 1
    have h2 := congrFun hkl 2
    simp [normal, d2, r2] at h0 h1 h2
    subst h2
    have := Real.sin_sq_add_cos_sq t
    have h3 : (1:ℝ) = 0 := by linear_combination Real.cos t * h1 - Real.sin t * h0 - this
    norm_num at h3
