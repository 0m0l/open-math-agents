import OMAStatements.S_mo_478668

open OMA.S_mo_478668

theorem OMA.solution : type_of% @OMA.S_mo_478668.main := by
  intro k f x y hy hf hdf g
  have hp (a : ℝ) {v : ℝ} (hv : 0 < v) :
      HasDerivAt (fun t : ℝ => ((t ^ a : ℝ) : ℂ))
        ((a : ℂ) * ↑(v ^ (a - 1))) v := by
    simpa only [Complex.ofReal_mul] using
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hv.ne')).ofReal_comp
  have hx (u : ℝ) : partialX g u y = ↑(y ^ (k / 2)) * partialX f u y := by
    unfold partialX
    exact deriv_const_mul_field _
  have hxx : partialX (partialX g) x y =
      ↑(y ^ (k / 2)) * partialX (partialX f) x y := by
    change deriv (fun u => partialX g u y) x = _
    simp only [hx]
    exact deriv_const_mul_field _
  have hd : HasDerivAt (f x) (partialY f x y) y := hf.self_of_nhds.hasDerivAt
  have hd' : HasDerivAt (partialY f x) (partialY (partialY f) x y) y :=
    hdf.hasDerivAt
  have hyy := ((((hp (k / 2 - 1) hy).const_mul ((k / 2 : ℝ) : ℂ)).mul hd).add
    ((hp (k / 2) hy).mul hd'))
  have he : partialY g x =ᶠ[nhds y]
      fun v => ((k / 2 : ℝ) : ℂ) * ↑(v ^ (k / 2 - 1)) * f x v +
        ↑(v ^ (k / 2)) * partialY f x v := by
    filter_upwards [hf, lt_mem_nhds hy] with v hv hvpos
    exact ((hp (k / 2) hvpos).mul hv.hasDerivAt).deriv
  have hmain : maassLaplacian k g x y =
      ↑(y ^ (k / 2)) * (hypLaplacian k f x y +
        ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * f x y) := by
    have hr (a : ℝ) : y ^ a = y ^ (a - 1) * y := by
      rw [Real.rpow_sub_one hy.ne', div_mul_cancel₀ _ hy.ne']
    have h2 := (hyy.congr_of_eventuallyEq he).deriv
    change partialY (partialY g) x y = _ at h2
    rw [maassLaplacian, hxx, hx, h2, hypLaplacian, hr (k / 2), hr (k / 2 - 1)]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨hmain, fun hcr hh => ?_⟩
  have hz : hypLaplacian k f x y = 0 := by
    rw [hypLaplacian, hh, hcr, mul_zero, mul_zero, add_zero]
  refine ⟨hz, ?_⟩
  rw [hmain, hz]
  dsimp [g]
  ring
