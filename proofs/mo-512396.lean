import OMAStatements.S_mo_512396

open scoped BigOperators Topology
open Filter MeasureTheory

namespace OMA.S_mo_512396

noncomputable section

private def density (L : Lagrangian) (x u : Spacetime) : ℝ :=
  u.1 * L x (velocity u)

private theorem segmentAction_derivative (L : Lagrangian) (x u : Spacetime)
    (hL : Continuous (fun y => L y (velocity u))) :
    HasDerivAt (segmentAction L x u) (density L x u) 0 := by
  let f : ℝ → ℝ := fun t => L (t, x.2 + (t - x.1) • velocity u) (velocity u)
  have hf : Continuous f := by
    apply hL.comp
    fun_prop
  have hclock : HasDerivAt (fun t : ℝ => x.1 + t * u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add x.1
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable x.1 x.1) hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt
  have he : x.1 = x.1 + (0 : ℝ) * u.1 := by simp
  have h := hFTC.comp_of_eq 0 hclock he
  simp only [f, sub_self, zero_smul, add_zero] at h
  rw [mul_comm] at h
  with_unfolding_all exact h

private theorem momentum_apply (L : Lagrangian) (x : Spacetime) (v z : Space) :
    fderiv ℝ (L x) v z = ∑ i, z i * momentum L x v i := by
  classical
  have hz : (∑ i : Fin 3, z i • (Pi.single i (1 : ℝ))) = z := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  let d := fderiv ℝ (L x) v
  simpa only [map_sum, map_smul, smul_eq_mul, momentum] using (congrArg d hz).symm

private theorem timelike_clock_ne_zero {u : Spacetime} (hu : Timelike u) : u.1 ≠ 0 := by
  intro h
  have hn : 0 ≤ ∑ i : Fin 3, u.2 i * u.2 i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (u.2 i)
  unfold Timelike eta at hu
  rw [h, zero_mul, zero_sub] at hu
  linarith

private theorem density_derivative (L : Lagrangian) (x u w : Spacetime) (hu : Timelike u)
    (hL : DifferentiableAt ℝ (L x) (velocity u)) :
    HasDerivAt (fun t : ℝ => density L x (u + t • w))
      (-eta (fourMomentum L x (velocity u)) w) 0 := by
  let v := velocity u
  let d := fderiv ℝ (L x) v
  have ha := timelike_clock_ne_zero hu
  have hclock : HasDerivAt (fun t : ℝ => u.1 + t * w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add u.1
  have hspatial : HasDerivAt (fun t : ℝ => u.2 + t • w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.2).const_add u.2
  have hvel : HasDerivAt (fun t : ℝ => velocity (u + t • w))
      (u.1⁻¹ • (w.2 - w.1 • v)) 0 := by
    have h := (hclock.inv (by simpa using ha)).smul hspatial
    have hcoeff : (u.1 + 0 * w.1)⁻¹ • w.2 +
        (-w.1 / (u.1 + 0 * w.1) ^ 2) • (u.2 + (0 : ℝ) • w.2) =
        u.1⁻¹ • (w.2 - w.1 • v) := by
      ext i
      simp [v, velocity, Pi.smul_apply, smul_eq_mul]
      field_simp [ha]
      ring
    change HasDerivAt _ ((u.1 + 0 * w.1)⁻¹ • w.2 +
        (-w.1 / (u.1 + 0 * w.1) ^ 2) • (u.2 + (0 : ℝ) • w.2)) 0 at h
    rw [hcoeff] at h
    with_unfolding_all exact h
  have hval : v = velocity (u + (0 : ℝ) • w) := by simp [v]
  have hlag := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hvel hval
  have hcalc : w.1 * L x v + u.1 * d (u.1⁻¹ • (w.2 - w.1 • v)) =
      -eta (fourMomentum L x v) w := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
      map_sub, map_smul, smul_eq_mul]
    change w.1 * L x v + (fderiv ℝ (L x) v w.2 - w.1 * fderiv ℝ (L x) v v) =
      -(((∑ i, v i * momentum L x v i) - L x v) * w.1 -
        ∑ i, momentum L x v i * w.2 i)
    rw [momentum_apply L x v v, momentum_apply L x v w.2]
    have hsum : (∑ i, w.2 i * momentum L x v i) = ∑ i, momentum L x v i * w.2 i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
    ring
  have hp := hclock.mul hlag
  simp only [Function.comp_apply, zero_smul, zero_mul, add_zero] at hp
  rw [hcalc] at hp
  with_unfolding_all exact hp

private theorem pairing_ext (a b : Spacetime) (h : ∀ w, eta a w = eta b w) : a = b := by
  classical
  apply Prod.ext
  · simpa [eta] using h (1, 0)
  · funext i
    have hi := h (0, Pi.single i 1)
    simpa [eta, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using hi

theorem covariance (L L' : Lagrangian) (Λ : Spacetime ≃L[ℝ] Spacetime)
    (hΛ : IsLorentz Λ) (hL : Regular L) (hL' : Regular L')
    (hS : ∀ x u, Timelike u → ∀ r,
      segmentAction L x u r = segmentAction L' (Λ x) (Λ u) r)
    (x u : Spacetime) (hu : Timelike u) :
    fourMomentum L' (Λ x) (velocity (Λ u)) = Λ (fourMomentum L x (velocity u)) := by
  have htime (z : Spacetime) (hz : Timelike z) : Timelike (Λ z) := by
    unfold Timelike
    rw [hΛ]
    exact hz
  have hdensity (z : Spacetime) (hz : Timelike z) :
      density L x z = density L' (Λ x) (Λ z) := by
    have h := segmentAction_derivative L x z (hL x z hz).1
    have h' := segmentAction_derivative L' (Λ x) (Λ z) (hL' (Λ x) (Λ z) (htime z hz)).1
    rw [← h.deriv, ← h'.deriv, funext (hS x z hz)]
  apply pairing_ext
  intro y
  let w : Spacetime := Λ.symm y
  have hwy : Λ w = y := Λ.apply_symm_apply y
  have hc : Continuous (fun t : ℝ => eta (u + t • w) (u + t • w)) := by
    unfold eta
    fun_prop
  have hneigh : ∀ᶠ t : ℝ in 𝓝 0, Timelike (u + t • w) := by
    have hp : 0 < eta (u + (0 : ℝ) • w) (u + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero, Timelike] using hu
    exact hc.continuousAt.eventually (lt_mem_nhds hp)
  have heq : (fun t : ℝ => density L x (u + t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => density L' (Λ x) (Λ u + t • Λ w)) := by
    filter_upwards [hneigh] with t ht
    simpa only [map_add, map_smul] using hdensity _ ht
  have h := density_derivative L x u w hu (hL x u hu).2
  have h' := density_derivative L' (Λ x) (Λ u) (Λ w) (htime u hu)
    (hL' (Λ x) (Λ u) (htime u hu)).2
  have hpair := neg_inj.mp (h'.deriv.symm.trans (heq.deriv_eq.symm.trans h.deriv))
  rw [← hwy, hΛ]
  exact hpair

end

end OMA.S_mo_512396

theorem OMA.solution : type_of% @OMA.S_mo_512396.main :=
  OMA.S_mo_512396.covariance
