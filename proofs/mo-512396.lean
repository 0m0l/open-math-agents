import OMAStatements.S_mo_512396

open OMA.S_mo_512396
open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.P_mo_512396

lemma time_ne (u : Spacetime) (h : Timelike u) : u.1 ≠ 0 := by
  intro hz
  unfold Timelike eta at h
  rw [hz, zero_mul, zero_sub] at h
  have hs : 0 ≤ ∑ i, u.2 i * u.2 i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

lemma seg_deriv (L : Lagrangian) (hL : Regular L) (x u : Spacetime)
    (hu : Timelike u) :
    HasDerivAt (segmentAction L x u) (u.1 * L x (velocity u)) 0 := by
  let f : ℝ → ℝ := fun t => L (t, x.2 + (t - x.1) • velocity u) (velocity u)
  have hf : Continuous f := (hL x u hu).1.comp (by fun_prop)
  have h := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable x.1 x.1) (hf.stronglyMeasurableAtFilter volume (𝓝 x.1))
    hf.continuousAt
  have hg : HasDerivAt (fun r : ℝ => x.1 + r * u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add x.1
  have h' := h.comp_of_eq 0 hg (by simp)
  unfold segmentAction
  simpa [f, Function.comp_def, mul_comm] using h'

lemma map_coords (D : Space →L[ℝ] ℝ) (v : Space) :
    D v = ∑ i, v i * D (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum]

lemma hom_deriv (L : Lagrangian) (hL : Regular L) (x u w : Spacetime)
    (hu : Timelike u) :
    HasDerivAt (fun t : ℝ =>
      (u + t • w).1 * L x (velocity (u + t • w)))
      (-eta (fourMomentum L x (velocity u)) w) 0 := by
  have hn := time_ne u hu
  have ht : HasDerivAt (fun t : ℝ => u.1 + t * w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add u.1
  have hs : HasDerivAt (fun t : ℝ => u.2 + t • w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.2).const_add u.2
  have hi := ht.inv (by simpa using hn)
  have hv : HasDerivAt (fun t : ℝ => velocity (u + t • w))
      (u.1⁻¹ • w.2 + (-w.1 / u.1 ^ 2) • u.2) 0 := by
    change HasDerivAt (fun t : ℝ => (u.1 + t * w.1)⁻¹ • (u.2 + t • w.2)) _ 0
    have hv₀ := hi.smul hs
    change HasDerivAt (fun t : ℝ => (u.1 + t * w.1)⁻¹ • (u.2 + t • w.2)) _ 0 at hv₀
    simpa only [Pi.inv_apply, zero_mul, add_zero, zero_smul] using hv₀
  let D := fderiv ℝ (L x) (velocity u)
  have hd : HasFDerivAt (L x) D (velocity (u + (0 : ℝ) • w)) := by
    simpa [D] using (hL x u hu).2.hasFDerivAt
  have hl := hd.comp_hasDerivAt 0 hv
  have hp := ht.mul hl
  have he : w.1 * L x (velocity u) +
      u.1 * D (u.1⁻¹ • w.2 + (-w.1 / u.1 ^ 2) • u.2) =
      -eta (fourMomentum L x (velocity u)) w := by
    simp only [eta, fourMomentum, energy, momentum, velocity]
    change _ = -((∑ i, (u.1⁻¹ * u.2 i) * D (Pi.single i 1) -
      L x (velocity u)) * w.1 - ∑ i, D (Pi.single i 1) * w.2 i)
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    rw [map_coords D w.2, map_coords D u.2]
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (D _) (w.2 _)]
    field_simp
    simp only [velocity]
    ring
  change HasDerivAt (fun t : ℝ => (u + t • w).1 * L x (velocity (u + t • w))) _ 0 at hp
  have hp' : HasDerivAt (fun t : ℝ => (u + t • w).1 * L x (velocity (u + t • w)))
      (w.1 * L x (velocity u) + u.1 * D (u.1⁻¹ • w.2 + (-w.1 / u.1 ^ 2) • u.2)) 0 := by
    simpa only [Function.comp_apply, zero_mul, add_zero, zero_smul] using hp
  rw [he] at hp'
  exact hp'

lemma eta_inj (a b : Spacetime) (h : ∀ w, eta a w = eta b w) : a = b := by
  apply Prod.ext
  · simpa [eta] using h (1, 0)
  · funext i
    have hi := h (0, Pi.single i 1)
    simp [eta, Pi.single_apply, Finset.sum_ite_eq', eq_comm] at hi
    exact hi

end OMA.P_mo_512396

open OMA.P_mo_512396

theorem OMA.solution : type_of% @OMA.S_mo_512396.main := by
  intro L L' Λ hΛ hL hL' hA x u hu
  unfold IsLorentz at hΛ
  have hu' : Timelike (Λ u) := by simpa [Timelike, hΛ] using hu
  have hom (v : Spacetime) (hv : Timelike v) :
      v.1 * L x (velocity v) = (Λ v).1 * L' (Λ x) (velocity (Λ v)) := by
    have hv' : Timelike (Λ v) := by simpa [Timelike, hΛ] using hv
    exact (seg_deriv L hL x v hv).unique (by
      rw [show segmentAction L x v = segmentAction L' (Λ x) (Λ v) from funext (hA x v hv)]
      exact seg_deriv L' hL' (Λ x) (Λ v) hv')
  apply eta_inj
  intro z
  let w := Λ.symm z
  have hw : Λ w = z := Λ.apply_symm_apply z
  have hc : Continuous (fun t : ℝ => eta (u + t • w) (u + t • w)) := by
    unfold eta
    fun_prop
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), Timelike (u + t • w) := by
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa [Timelike] using hu)
  have he : (fun t : ℝ => (u + t • w).1 * L x (velocity (u + t • w))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (Λ u + t • Λ w).1 * L' (Λ x) (velocity (Λ u + t • Λ w))) := by
    filter_upwards [ht] with t h
    simpa [map_add, map_smul] using hom (u + t • w) h
  have h := (hom_deriv L hL x u w hu).unique
    ((hom_deriv L' hL' (Λ x) (Λ u) (Λ w) hu').congr_of_eventuallyEq he)
  rw [← hw, hΛ]
  linarith
