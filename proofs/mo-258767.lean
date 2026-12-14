import OMAStatements.S_mo_258767

open OMA.S_mo_258767

namespace OMA.P_mo_258767

open scoped unitInterval
open Filter Topology

lemma pn_nonneg (z : ℂ × ℂ) : 0 ≤ planeNorm z := Real.sqrt_nonneg _
lemma pn_sq (z : ℂ × ℂ) : planeNorm z ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)
lemma pn_zero : planeNorm (0 : ℂ × ℂ) = 0 := by simp [planeNorm]
lemma pn_eq_zero (z : ℂ × ℂ) : planeNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hs := pn_sq z
    rw [h] at hs
    have h1 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  · rintro rfl
    exact pn_zero
lemma pn_pos {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < planeNorm z :=
  lt_of_le_of_ne (pn_nonneg z) (Ne.symm (mt (pn_eq_zero z).mp hz))
lemma pn_smul (r : ℝ) (hr : 0 ≤ r) (z : ℂ × ℂ) :
    planeNorm (r • z) = r * planeNorm z := by
  change Real.sqrt (‖r • z.1‖ ^ 2 + ‖r • z.2‖ ^ 2) = r * Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  simp only [norm_smul, Real.norm_of_nonneg hr]
  rw [show (r * ‖z.1‖) ^ 2 + (r * ‖z.2‖) ^ 2 = r ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
lemma pn_cont : Continuous planeNorm := by unfold planeNorm; fun_prop
lemma norm_le_pn (z : ℂ × ℂ) : ‖z‖ ≤ planeNorm z := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖]), Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])⟩

noncomputable def sh (a : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1, z.2 + ((a * ‖z.1‖ : ℝ) : ℂ))
lemma sh_zero (a : ℝ) : sh a 0 = 0 := by simp [sh]
lemma sh_inv (a : ℝ) (z : ℂ × ℂ) : sh (-a) (sh a z) = z := by
  ext <;> simp [sh, add_assoc]
lemma sh_nonzero (a : ℝ) {z : ℂ × ℂ} (hz : z ≠ 0) : sh a z ≠ 0 := by
  intro h
  apply hz
  rw [← sh_inv a z, h, sh_zero]
lemma sh_smul (a r : ℝ) (hr : 0 ≤ r) (z : ℂ × ℂ) :
    sh a (r • z) = r • sh a z := by
  apply Prod.ext
  · rfl
  · simp [sh, norm_smul, Real.norm_of_nonneg hr, Complex.real_smul, mul_add]
    ring
lemma sh_cont (a : ℝ) : Continuous (sh a) := by unfold sh; fun_prop

noncomputable def scale (a : ℝ) (z : ℂ × ℂ) : ℝ := planeNorm z / planeNorm (sh a z)
noncomputable def ns (a : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := scale a z • sh a z
lemma ns_zero (a : ℝ) : ns a 0 = 0 := by simp [ns, sh_zero]
lemma scale_pos (a : ℝ) {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < scale a z :=
  div_pos (pn_pos hz) (pn_pos (sh_nonzero a hz))
lemma ns_norm (a : ℝ) (z : ℂ × ℂ) : planeNorm (ns a z) = planeNorm z := by
  by_cases hz : z = 0
  · simp [hz, ns_zero]
  · rw [ns, pn_smul _ (scale_pos a hz).le, scale, div_mul_cancel₀ _ (pn_pos (sh_nonzero a hz)).ne']
lemma ns_inv (a : ℝ) (z : ℂ × ℂ) : ns (-a) (ns a z) = z := by
  by_cases hz : z = 0
  · simp [hz, ns_zero]
  have hr := scale_pos a hz
  have he : sh (-a) (ns a z) = scale a z • z := by
    rw [ns, sh_smul _ _ hr.le, sh_inv]
  rw [ns, scale, ns_norm, he, pn_smul _ hr.le, smul_smul]
  have h : planeNorm z / (scale a z * planeNorm z) * scale a z = 1 := by
    field_simp [(pn_pos hz).ne', hr.ne']
  rw [h, one_smul]
lemma ns_cont (a : ℝ) : Continuous (ns a) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, ns_zero, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) 
      (show Tendsto planeNorm (𝓝 (0 : ℂ × ℂ)) (𝓝 0) by
        simpa only [ContinuousAt, pn_zero] using pn_cont.continuousAt (x := (0 : ℂ × ℂ)))
    exact (norm_le_pn _).trans_eq (ns_norm a x)
  · unfold ns scale
    exact (pn_cont.continuousAt.div (pn_cont.comp (sh_cont a)).continuousAt
      (pn_pos (sh_nonzero a hz)).ne').smul (sh_cont a).continuousAt

noncomputable def F : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) :=
  (Homeomorph.prodComm ℂ ℂ).trans
    { toFun := ns 1
      invFun := ns (-1)
      left_inv := ns_inv 1
      right_inv := fun z => by simpa using ns_inv (-1) z
      continuous_toFun := ns_cont 1
      continuous_invFun := ns_cont (-1) }
lemma F_zero : F 0 = 0 := ns_zero 1
lemma F_norm (z : ℂ × ℂ) : planeNorm (F z) = planeNorm z := by
  change planeNorm (ns 1 (z.2,z.1)) = planeNorm z
  rw [ns_norm]
  simp [planeNorm, add_comm]
lemma F_line (w : ℂ) : F (0,w) = scale 1 (w,0) • (w, ((‖w‖ : ℝ) : ℂ)) := by
  change ns 1 (w,0) = _
  simp [ns, sh]
lemma line_bound (z : ℂ × ℂ) (hz : z ∈ F '' line ∪ line) : planeNorm z ≤ 2 * ‖z.2‖ := by
  have h : ‖z.1‖ ≤ ‖z.2‖ := by
    rcases hz with ⟨⟨u,w⟩, hu, rfl⟩ | hu
    · change u = 0 at hu
      subst u
      rw [F_line]
      simp [norm_smul, Complex.norm_of_nonneg (norm_nonneg w)]
    · change z.1 = 0 at hu
      simp [hu]
  have hs := pn_sq z
  nlinarith [pn_nonneg z, norm_nonneg z.1, norm_nonneg z.2,
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg z.2) (norm_nonneg z.1))]
lemma val_X (z : ℂ × ℂ) : value (MvPolynomial.X 1) z = z.2 := by
  simp [value]

end OMA.P_mo_258767

open OMA.P_mo_258767
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_258767.main := by
  refine ⟨MvPolynomial.X 1, F, 1, 0, ContinuousMap.const _ 1, F_zero, F_norm, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro z hz _
    rw [val_X]
    constructor
    · intro h
      have hh := line_bound z hz
      rw [h, norm_zero, mul_zero] at hh
      exact (pn_eq_zero z).mp (le_antisymm hh (pn_nonneg z))
    · rintro rfl
      rfl
  · refine ⟨1/2, by norm_num, fun z hz => ?_⟩
    rw [pow_one, val_X]
    linarith [line_bound z hz]
  · intro z
    rw [val_X]
    have hz : (z : ℂ) ≠ 0 := by
      intro h
      have := Circle.norm_coe z
      rw [h, norm_zero] at this
      norm_num at this
    have hr := scale_pos 1 (z := ((z : ℂ),0)) (by exact fun h => hz (congrArg Prod.fst h))
    have hv : (F (0,(z : ℂ))).2 = (scale 1 ((z : ℂ),0) : ℂ) := by
      rw [F_line]
      change scale 1 ((z : ℂ),0) • ((‖(z : ℂ)‖ : ℝ) : ℂ) = _
      rw [Circle.norm_coe]
      simp [Complex.real_smul]
    rw [hv, Complex.norm_of_nonneg hr.le, div_self (by exact_mod_cast hr.ne')]
    rfl
  · classical
    simp [orderAtOrigin, MvPolynomial.support_X, Finsupp.sum_single_index]
  · refine ⟨ContinuousMap.const _ 0, ?_, ?_⟩
    · intro t
      simp [Circle.exp_zero]
    · simp
