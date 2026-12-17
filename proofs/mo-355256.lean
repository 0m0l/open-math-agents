import OMAStatements.S_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  let k := Real.pi / L
  let u : ℝ → ℝ := fun x => Real.sin (k * x)
  let v : ℝ → ℝ := fun x => Real.cos (k * x)
  change u 0 = 0 ∧ u L = 0 ∧ u (L/2) = 1 ∧
    deriv v 0 = 0 ∧ deriv v L = 0 ∧ v 0 = 1 ∧
    (∀ x, deriv (deriv u) x = -(k^2)*u x) ∧
    (∀ x, deriv (deriv v) x = -(k^2)*v x)
  have hk (x : ℝ) : HasDerivAt (fun t : ℝ => k * t) k x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul k
  have hu (x : ℝ) : HasDerivAt u (v x * k) x := (hk x).sin
  have hv (x : ℝ) : HasDerivAt v (-u x * k) x := (hk x).cos
  have hdu : deriv u = fun x => v x * k := funext fun x => (hu x).deriv
  have hdv : deriv v = fun x => -u x * k := funext fun x => (hv x).deriv
  have hkL : k * L = Real.pi := div_mul_cancel₀ _ (ne_of_gt hL)
  refine ⟨by simp [u], by simp [u, hkL], ?_, by simp [hdv, u],
    by simp [hdv, u, hkL], by simp [v], ?_, ?_⟩
  · change Real.sin (k * (L / 2)) = 1
    rw [← mul_div_assoc, hkL, Real.sin_pi_div_two]
  · intro x
    rw [hdu, ((hv x).mul_const k).deriv]
    ring
  · intro x
    rw [hdv]
    have h := (((hu x).neg).mul_const k).deriv
    simp only [Pi.neg_apply] at h
    rw [h]
    ring
