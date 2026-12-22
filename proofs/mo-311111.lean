import OMAStatements.S_mo_311111

open Complex Set Filter Topology
open OMA.S_mo_311111

namespace OMA.S_mo_311111

noncomputable section

/-- A map sufficiently close to the identity on a circle has a zero in the disk.
The use of uniqueness of a lift is adapted from `square_argument` in mo-350545.lean. -/
private theorem exists_zero_in_disk {H : ℂ → ℂ} (hH : Continuous H)
    {r : ℝ} (hr : 0 < r) (hclose : ∀ z : ℂ, ‖z‖ = r → ‖H z - z‖ < r) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ H z = 0 := by
  by_contra! hn
  let D := Metric.closedBall (0 : ℂ) r
  let center : D := ⟨0, Metric.mem_closedBall_self hr.le⟩
  let : ContractibleSpace D := Metric.contractibleSpace_closedBall hr.le
  let : LocallyPathConnectedSpace D := Convex.locallyPathConnectedSpace ℂ (convex_closedBall _ _)
  have hne (z : D) : H z ≠ 0 := by
    apply hn z
    have hz := Metric.mem_closedBall.mp z.2
    rwa [dist_zero_right] at hz
  let F : C(D, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨H z, hne z⟩, (hH.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F center (Complex.log (H 0)) (Subtype.ext (Complex.exp_log (hne center)))
  have hLift (z : D) : Complex.exp (L z) = H z :=
    congrArg Subtype.val (congrFun hL z)
  let e (t : ℝ) : ℂ := (t : ℂ) * I
  let γ (t : ℝ) : ℂ := (r : ℂ) * Complex.exp (e t)
  have hγnorm (t : ℝ) : ‖γ t‖ = r := by
    simp [γ, e, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  let p (t : ℝ) : D := ⟨γ t, by simpa [D, Metric.mem_closedBall, dist_zero_right] using (hγnorm t).le⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    dsimp [γ, e]
    fun_prop
  have hγne (t : ℝ) : γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [hγnorm]; exact hr.ne')
  let q (t : ℝ) : ℂ := H (γ t) / γ t
  have hq (t : ℝ) : q t ∈ Complex.slitPlane := by
    have hratio : ‖(H (γ t) - γ t) / γ t‖ < 1 := by
      rw [norm_div, hγnorm, div_lt_iff₀ hr, one_mul]
      exact hclose _ (hγnorm t)
    have heq : q t = 1 + (H (γ t) - γ t) / γ t := by
      simp [q, sub_div, div_self (hγne t)]
    rw [heq]
    exact Complex.mem_slitPlane_of_norm_lt_one hratio
  have hqc : Continuous q :=
    (hH.comp (continuous_subtype_val.comp hp)).div (continuous_subtype_val.comp hp) hγne
  have hlog : Continuous (fun t => Complex.log (q t)) :=
    continuous_iff_continuousAt.mpr fun t => hqc.continuousAt.clog (hq t)
  let k (t : ℝ) : ℂ := L (p t) - Complex.log (q t) - e t
  have hkc : Continuous k := by
    dsimp only [k, e]
    exact ((L.continuous.comp hp).sub hlog).sub (by fun_prop)
  have hExp (t : ℝ) : Complex.exp (k t) = (r : ℂ) := by
    have ht : H (γ t) ≠ 0 := hne (p t)
    dsimp only [k]
    rw [Complex.exp_sub, Complex.exp_sub, hLift, Complex.exp_log (div_ne_zero ht (hγne t))]
    change H (γ t) / (H (γ t) / γ t) / Complex.exp (e t) = (r : ℂ)
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht]
    simp [γ, Complex.exp_ne_zero]
  have hk : k 0 = k (2 * Real.pi) :=
    Complex.isCoveringMap_exp.const_of_comp hkc
      (fun s t => Subtype.ext ((hExp s).trans (hExp t).symm)) _ _
  have he : e (2 * Real.pi) = 2 * (Real.pi : ℂ) * I := by simp [e]
  have hγ : γ (2 * Real.pi) = γ 0 := by
    simp [γ, e, Complex.exp_two_pi_mul_I]
  have hpend : p (2 * Real.pi) = p 0 := Subtype.ext hγ
  have hqend : q (2 * Real.pi) = q 0 := by simp only [q, hγ]
  change L (p 0) - Complex.log (q 0) - e 0 =
    L (p (2 * Real.pi)) - Complex.log (q (2 * Real.pi)) - e (2 * Real.pi) at hk
  rw [hpend, hqend, he] at hk
  simp only [e, Complex.ofReal_zero, zero_mul, sub_zero] at hk
  have hzero := sub_eq_self.mp hk.symm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hzero

private def minor (a b : ℝ × ℂ) : ℂ :=
  a.1 • b.2 - b.1 • a.2

private def witness (z : ℂ) : ℝ × ℂ :=
  (Real.sin z.re, (Real.sin z.re * Real.sin z.im : ℝ) - (Real.cos z.im : ℝ) * I)

private theorem witness_periodic : TorusPeriodic witness := by
  constructor
  · intro z
    simp [witness, Real.sin_add_two_pi]
  · intro z
    simp [witness, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem witness_smooth : ContDiff ℝ 1 witness := by
  have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hcoe : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold witness
  exact (Real.contDiff_sin.comp hre).prodMk
    ((hcoe.comp ((Real.contDiff_sin.comp hre).mul (Real.contDiff_sin.comp him))).sub
      ((hcoe.comp (Real.contDiff_cos.comp him)).mul contDiff_const))

private theorem sin_re_derivative (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.sin w.re) (Real.cos z.re • Complex.reCLM) z :=
  (Real.hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

private theorem sin_im_derivative (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.sin w.im) (Real.cos z.im • Complex.imCLM) z :=
  (Real.hasDerivAt_sin z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

private theorem cos_re_derivative (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.cos w.re) (-Real.sin z.re • Complex.reCLM) z :=
  (Real.hasDerivAt_cos z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

private theorem cos_im_derivative (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.cos w.im) (-Real.sin z.im • Complex.imCLM) z :=
  (Real.hasDerivAt_cos z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

private theorem witness_columns (z : ℂ) :
    fderiv ℝ witness z 1 = (Real.cos z.re, ((Real.cos z.re * Real.sin z.im : ℝ) : ℂ)) ∧
    fderiv ℝ witness z I = (0, (Real.sin z.re * Real.cos z.im : ℝ) + (Real.sin z.im : ℝ) * I) := by
  have hx := sin_re_derivative z
  have hy := sin_im_derivative z
  have hxy := Complex.ofRealCLM.hasFDerivAt.comp z (hx.mul hy)
  have hcos := Complex.ofRealCLM.hasFDerivAt.comp z (cos_im_derivative z)
  have hd : HasFDerivAt witness _ z := hx.prodMk (hxy.sub (hcos.mul_const I))
  rw [hd.fderiv]
  constructor <;> simp [Complex.real_smul, mul_comm]

private def model (z : ℂ) : ℂ :=
  (Real.cos z.re : ℂ) * ((Real.sin z.re * Real.cos z.im : ℝ) + (Real.sin z.im : ℝ) * I)

private theorem witness_minor (z : ℂ) : minor (fderiv ℝ witness z 1) (fderiv ℝ witness z I) = model z := by
  rw [(witness_columns z).1, (witness_columns z).2]
  simp [minor, model, Complex.real_smul, mul_add]

private theorem model_derivative :
    HasFDerivAt model (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hx := Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) (cos_re_derivative 0)
  have hxy := Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ)
    ((sin_re_derivative 0).mul (cos_im_derivative 0))
  have hy := Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) (sin_im_derivative 0)
  have h := hx.mul (hxy.add (hy.mul_const I))
  refine (show HasFDerivAt model _ 0 from h).congr_fderiv ?_
  ext z : 1
  simpa [Complex.real_smul, mul_comm] using Complex.re_add_im z

private def columns (f : ℂ → ℝ × ℂ) (z : ℂ) : (ℝ × ℂ) × (ℝ × ℂ) :=
  (fderiv ℝ f z 1, fderiv ℝ f z I)

private theorem columns_continuous {f : ℂ → ℝ × ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (columns f) :=
  let h := hf.continuous_fderiv one_ne_zero
  (h.clm_apply continuous_const).prodMk (h.clm_apply continuous_const)

private theorem columns_dist_lt {f g : ℂ → ℝ × ℂ} {ε : ℝ}
    (h : CloseInC1 ε f g) (z : ℂ) : dist (columns g z) (columns f z) < ε := by
  have hbound (w : ℂ) (hw : ‖w‖ = 1) :
      ‖(fderiv ℝ g z - fderiv ℝ f z) w‖ < ε := by
    have hle := (fderiv ℝ g z - fderiv ℝ f z).le_opNorm w
    rw [hw, mul_one] at hle
    exact hle.trans_lt (h z).2
  simpa [dist_eq_norm, columns, Prod.norm_def, max_lt_iff] using
    And.intro (hbound 1 norm_one) (hbound I Complex.norm_I)

/-- If the first coordinate of the first column is nonzero, the minor detects
linear dependence of the two columns. -/
private theorem minor_ne_zero_of_injective (D : ℂ →L[ℝ] ℝ × ℂ)
    (hD : Function.Injective D) (hfirst : (D 1).1 ≠ 0) :
    minor (D 1) (D I) ≠ 0 := by
  intro hminor
  have hdep : D ((D 1).1 • I) = D ((D I).1 • (1 : ℂ)) := by
    rw [map_smul, map_smul]
    exact Prod.ext (mul_comm _ _) (sub_eq_zero.mp hminor)
  have him := congrArg Complex.im (hD hdep)
  simp at him
  exact hfirst him

private theorem solution_aux : type_of% @OMA.S_mo_311111.main := by
  intro hdense
  have hmodel : ∀ᶠ z in 𝓝 (0 : ℂ), ‖model z - z‖ ≤ (1 / 2) * ‖z‖ := by
    simpa [model] using model_derivative.isLittleO.bound (c := 1 / 2) (by norm_num)
  have hcols := columns_continuous witness_smooth
  have hval : columns witness 0 = ((1, 0), (0, 0)) := by
    simp [columns, (witness_columns 0).1, (witness_columns 0).2]
  have hnorm : ∀ᶠ z in 𝓝 (0 : ℂ), ‖columns witness z‖ < 2 :=
    hcols.norm.continuousAt.eventually_lt continuousAt_const (by norm_num [hval, Prod.norm_def])
  have hfirst : ∀ᶠ z in 𝓝 (0 : ℂ), 1 / 2 < (columns witness z).1.1 :=
    continuousAt_const.eventually_lt hcols.fst.fst.continuousAt (by norm_num [hval])
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hmodel.and (hnorm.and hfirst))
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hball {z : ℂ} (hz : ‖z‖ ≤ r) :
      ‖model z - z‖ ≤ (1 / 2) * ‖z‖ ∧ ‖columns witness z‖ < 2 ∧
        1 / 2 < (columns witness z).1.1 :=
    hlocal (by rw [dist_zero_right]; dsimp [r] at hz; linarith)
  let K := Metric.closedBall (0 : (ℝ × ℂ) × (ℝ × ℂ)) 3
  have hminor : Continuous (Function.uncurry minor) := by
    unfold Function.uncurry minor
    fun_prop
  have hUC : UniformContinuousOn (Function.uncurry minor) K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hminor.continuousOn
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.mp hUC (r / 2) (by positivity)
  let ε := min δ (1 / 4)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  obtain ⟨g, _, hg, hinj, hclose⟩ := hdense witness witness_periodic witness_smooth ε hε
  have hdist (z : ℂ) : dist (columns g z) (columns witness z) < ε := columns_dist_lt hclose z
  have hεquarter : ε ≤ 1 / 4 := min_le_right _ _
  let H : ℂ → ℂ := Function.uncurry minor ∘ columns g
  have hH : Continuous H := hminor.comp (columns_continuous hg)
  have hboundary (z : ℂ) (hz : ‖z‖ = r) : ‖H z - z‖ < r := by
    have hlocalz := hball hz.le
    have hwK : columns witness z ∈ K := by
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      linarith [hlocalz.2.1]
    have hgK : columns g z ∈ K := by
      apply Metric.mem_closedBall.mpr
      have ht := dist_triangle (columns g z) (columns witness z) 0
      rw [dist_zero_right (columns witness z)] at ht
      linarith [hdist z, hlocalz.2.1]
    have hnear := hδbound _ hgK _ hwK ((hdist z).trans_le (min_le_left _ _))
    change dist (H z) (minor (fderiv ℝ witness z 1) (fderiv ℝ witness z I)) < r / 2 at hnear
    rw [witness_minor, dist_eq_norm] at hnear
    have ht := norm_add_le (H z - model z) (model z - z)
    rw [sub_add_sub_cancel] at ht
    linarith [hlocalz.1]
  obtain ⟨z, hz, hzero⟩ := exists_zero_in_disk hH hr hboundary
  have hfirst_close : |(columns g z).1.1 - (columns witness z).1.1| < ε := by
    calc
      _ = ‖((columns g z - columns witness z).1).1‖ := rfl
      _ ≤ ‖(columns g z - columns witness z).1‖ := norm_fst_le _
      _ ≤ ‖columns g z - columns witness z‖ := norm_fst_le _
      _ < ε := by simpa only [dist_eq_norm] using hdist z
  have hpos : 0 < (columns g z).1.1 := by
    linarith [(abs_lt.mp hfirst_close).1, (hball hz).2.2]
  exact minor_ne_zero_of_injective _ (hinj z) hpos.ne' hzero

end

end OMA.S_mo_311111

theorem OMA.solution : type_of% @OMA.S_mo_311111.main :=
  OMA.S_mo_311111.solution_aux
