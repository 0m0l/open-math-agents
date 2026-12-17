import OMAStatements.S_mse_2668341

open Function Filter Set
open scoped Topology OnePoint

namespace OMA.P_mse_2668341

open OMA.S_mse_2668341

private abbrev regular (D : ℝ) (t : ℕ) : Set ℂ :=
  {z | orbitDefined D t z ∧ EquicontinuousAt (fun n => (step D t)^[n]) z}

private lemma continuousAt_step (D : ℝ) (t : ℕ) {z : ℂ} (hz : z ≠ -1) :
    ContinuousAt (step D t) z := by
  have hden : (z + 1) ^ t ≠ 0 := pow_ne_zero _ (by simpa [add_eq_zero_iff_eq_neg] using hz)
  have hc : ContinuousAt (fun w : ℂ => 1 / (w + 1) ^ t) z :=
    continuousAt_const.div (by fun_prop) hden
  change ContinuousAt (fun w : ℂ => Complex.mk ((1 / (w + 1) ^ t).im * Real.sin D)
    ((1 / (w + 1) ^ t).re * Real.cos D)) z
  simp only [Complex.mk_eq_add_mul_I]
  exact ((Complex.continuous_ofReal.continuousAt.comp
    (Complex.continuous_im.continuousAt.comp hc |>.mul continuousAt_const))).add
      ((Complex.continuous_ofReal.continuousAt.comp
        (Complex.continuous_re.continuousAt.comp hc |>.mul continuousAt_const)).mul
          continuousAt_const)

private lemma regular_ne_pole {D : ℝ} {t : ℕ} {z : ℂ} (hz : z ∈ regular D t) :
    z ≠ -1 := by simpa using hz.1 0

private lemma regular_of_step {D : ℝ} {t : ℕ} {z : ℂ} (hz : z ≠ -1)
    (hf : step D t z ∈ regular D t) : z ∈ regular D t := by
  refine ⟨?_, ?_⟩
  · intro n
    cases n with
    | zero => simpa using hz
    | succ n => simpa only [iterate_succ_apply] using hf.1 n
  · apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨η, hη, hstep⟩ := Metric.equicontinuousAt_iff.mp hf.2 ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (continuousAt_step D t hz) η hη
    refine ⟨min δ ε, lt_min hδ hε, fun w hw n => ?_⟩
    obtain ⟨hwδ, hwε⟩ := lt_min_iff.mp hw
    cases n with
    | zero => simpa [dist_comm] using hwε
    | succ n => simpa only [iterate_succ_apply] using hstep (step D t w) (hcont hwδ) n

private lemma fatou_of_step {D : ℝ} {t : ℕ} {z : ℂ} (hz : z ≠ -1)
    (hf : step D t z ∈ fatou D t) : z ∈ fatou D t := by
  let U := (step D t) ⁻¹' fatou D t ∩ ({(-1 : ℂ)} : Set ℂ)ᶜ
  have hU : U ∈ 𝓝 z := inter_mem
    ((continuousAt_step D t hz) (isOpen_interior.mem_nhds hf))
    (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hz))
  exact mem_interior_iff_mem_nhds.mpr <|
    mem_of_superset hU fun w hw => regular_of_step hw.2 (interior_subset hw.1)

private noncomputable def mix (D : ℝ) (hs : Real.sin D ≠ 0) (hc : Real.cos D ≠ 0) :
    ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im * Real.sin D, z.re * Real.cos D⟩
  invFun z := ⟨z.im / Real.cos D, z.re / Real.sin D⟩
  left_inv z := by
    apply Complex.ext <;> simp [hc, hs]
  right_inv z := by
    apply Complex.ext <;> simp [hc, hs]
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I, div_eq_mul_inv]
    fun_prop

private lemma step_open_image {D : ℝ} {t : ℕ} (ht : 0 < t)
    (hs : Real.sin D ≠ 0) (hc : Real.cos D ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hpole : (-1 : ℂ) ∉ U) :
    IsOpen (step D t '' U) := by
  let : NeZero (-(t : ℤ)) := ⟨neg_ne_zero.mpr (by exact_mod_cast ht.ne')⟩
  have hshift : ∀ z ∈ U, (z : ℂ) + 1 ∈ ({(0 : ℂ)} : Set ℂ)ᶜ := by
    intro z hz
    simpa [add_eq_zero_iff_eq_neg] using (fun h : z = -1 => hpole (h ▸ hz))
  have h₁ := (Homeomorph.addRight (1 : ℂ)).isOpenMap.subtype_map hU hshift
  have h₂ := (Complex.isOpenQuotientMap_zpow_compl_zero (-(t : ℤ))).isOpenMap
  have hzero : IsOpen (({0} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
  have h₃ := hzero.isOpenMap_subtype_val
  have hopen := (mix D hs hc).isOpenMap.comp (h₃.comp (h₂.comp h₁))
  convert hopen univ isOpen_univ using 1
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz⟩, mem_univ _, ?_⟩
    change mix D hs hc ((z + 1) ^ (-(t : ℤ))) = step D t z
    rw [zpow_neg, zpow_natCast]
    simp only [step, one_div]
    rfl
  · rintro ⟨z, -, rfl⟩
    refine ⟨z, z.property, ?_⟩
    change step D t z = mix D hs hc (((z : ℂ) + 1) ^ (-(t : ℤ)))
    rw [zpow_neg, zpow_natCast]
    simp only [step, one_div]
    rfl

private lemma regular_step {D : ℝ} {t : ℕ}
    (hopen : ∀ {U : Set ℂ}, IsOpen U → (-1 : ℂ) ∉ U → IsOpen (step D t '' U))
    {z : ℂ} (hz : z ∈ regular D t) : step D t z ∈ regular D t := by
  refine ⟨fun n => ?_, ?_⟩
  · simpa only [← iterate_succ_apply] using hz.1 (n + 1)
  · apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, heq⟩ := Metric.equicontinuousAt_iff.mp hz.2 ε hε
    let V := Metric.ball z δ ∩ ({(-1 : ℂ)} : Set ℂ)ᶜ
    have hV : IsOpen V := Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl
    have hVp : (-1 : ℂ) ∉ V := fun h => h.2 (by simp)
    have hzV : z ∈ V := ⟨Metric.mem_ball_self hδ, by simpa using regular_ne_pole hz⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (hopen hV hVp) (step D t z) (mem_image_of_mem _ hzV)
    refine ⟨r, hr, fun w hw n => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hball (Metric.mem_ball.mpr hw)
    simpa only [← iterate_succ_apply] using heq v hv.1 (n + 1)

private lemma fatou_step {D : ℝ} {t : ℕ} (ht : 0 < t)
    (hs : Real.sin D ≠ 0) (hc : Real.cos D ≠ 0) {z : ℂ}
    (hz : z ∈ fatou D t) : step D t z ∈ fatou D t := by
  have hsub : step D t '' fatou D t ⊆ regular D t := by
    rintro _ ⟨w, hw, rfl⟩
    exact regular_step (fun hU hp => step_open_image ht hs hc hU hp) (interior_subset hw)
  have hne : (-1 : ℂ) ∉ fatou D t := fun h => regular_ne_pole (interior_subset h) rfl
  exact interior_maximal hsub (step_open_image ht hs hc isOpen_interior hne)
    (mem_image_of_mem _ hz)

private noncomputable def imaginary (x : ℝ) : ℂ := ⟨0, x⟩

private lemma step_zero (z : ℂ) : step 0 1 z = imaginary (((z + 1)⁻¹).re) := by
  simp [step, imaginary, one_div]

private lemma imaginary_ne_pole (x : ℝ) : imaginary x ≠ -1 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [imaginary] at hr

private lemma dist_imaginary (x y : ℝ) : dist (imaginary x) (imaginary y) = |x - y| := by
  rw [dist_eq_norm]
  simp only [imaginary, Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_add, ← sub_mul,
    ← Complex.ofReal_sub, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private noncomputable def scalar (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

private lemma step_imaginary (x : ℝ) : step 0 1 (imaginary x) = imaginary (scalar x) := by
  rw [step_zero, Complex.inv_re]
  simp [imaginary, scalar, Complex.normSq_apply, pow_two]

private lemma scalar_nonexpanding (x y : ℝ) : |scalar x - scalar y| ≤ |x - y| := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hden : 0 < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  have hdiff : scalar x - scalar y = (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    unfold scalar
    field_simp
    ring
  have hsum : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1),
      sq_nonneg (x + 1), sq_nonneg (y + 1), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [hdiff, abs_div, abs_of_pos hden, abs_mul, abs_sub_comm y x, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma iterates_imaginary (n : ℕ) (x : ℝ) :
    (step 0 1)^[n] (imaginary x) = imaginary (scalar^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, step_imaginary, iterate_succ_apply']

private lemma scalar_iterate_nonexpanding (n : ℕ) (x y : ℝ) :
    |scalar^[n] x - scalar^[n] y| ≤ |x - y| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (scalar_nonexpanding _ _).trans ih

private lemma fatou_zero_one : fatou 0 1 = ({(-1 : ℂ)} : Set ℂ)ᶜ := by
  apply Subset.antisymm
  · intro z hz
    exact regular_ne_pole (interior_subset hz)
  · apply interior_maximal _ isClosed_singleton.isOpen_compl
    intro z hz
    have hzne : z ≠ -1 := hz
    refine ⟨?_, Metric.equicontinuousAt_iff.mpr ?_⟩
    · intro n
      cases n with
      | zero => simpa using hzne
      | succ n =>
        rw [iterate_succ_apply, step_zero, iterates_imaginary]
        exact imaginary_ne_pole _
    · intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (continuousAt_step 0 1 hzne) ε hε
      refine ⟨min δ ε, lt_min hδ hε, fun w hw n => ?_⟩
      obtain ⟨hwδ, hwε⟩ := lt_min_iff.mp hw
      cases n with
      | zero => simpa [dist_comm] using hwε
      | succ n =>
        have hfirst : dist (step 0 1 z) (step 0 1 w) < ε := by
          rw [dist_comm]
          exact hcont hwδ
        simp only [iterate_succ_apply, step_zero, iterates_imaginary,
          dist_imaginary] at hfirst ⊢
        exact (scalar_iterate_nonexpanding _ _ _).trans_lt hfirst

private lemma axis_real_step (x : ℝ) : step 0 1 ((x : ℂ) - 1) = imaginary x⁻¹ := by
  rw [step_zero, sub_add_cancel, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma imaginary_zero : imaginary 0 = 0 := rfl

private lemma axis_imaginary_step (x : ℝ) : step 0 1 (imaginary x - 1) = 0 := by
  rw [step_zero, sub_add_cancel, Complex.inv_re]
  change imaginary (0 / _) = 0
  rw [zero_div, imaginary_zero]

private lemma no_continuous_sphere_extension :
    ¬ ∃ g : ℂ → OnePoint ℂ, ContinuousAt g (-1) ∧
      ∀ z : ℂ, z ≠ -1 → g z = (step 0 1 z : OnePoint ℂ) := by
  rintro ⟨g, hg, hagree⟩
  let l := 𝓝[>] (0 : ℝ)
  have : NeBot l := nhdsGT_neBot _
  have hpos : ∀ᶠ x in l, 0 < x := self_mem_nhdsWithin
  have hreal : Tendsto (fun x : ℝ => (x : ℂ) - 1) l (𝓝 (-1)) := by
    have h : Continuous (fun x : ℝ => (x : ℂ) - 1) :=
      Complex.continuous_ofReal.sub continuous_const
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have himag : Tendsto (fun x : ℝ => imaginary x - 1) l (𝓝 (-1)) := by
    have h : Continuous imaginary := by
      change Continuous (fun x : ℝ => Complex.mk 0 x)
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    have hsub : Continuous (fun x : ℝ => imaginary x - 1) := h.sub continuous_const
    simpa [imaginary_zero] using (hsub.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hreal_eq : (fun x : ℝ => g ((x : ℂ) - 1)) =ᶠ[l]
      fun x => (imaginary x⁻¹ : OnePoint ℂ) := by
    filter_upwards [hpos] with x hx
    rw [hagree _ ?_, axis_real_step]
    intro heq
    have hr := congrArg Complex.re heq
    simp at hr
    linarith
  have himag_eq : (fun x : ℝ => g (imaginary x - 1)) =ᶠ[l]
      fun _ => ((0 : ℂ) : OnePoint ℂ) := by
    filter_upwards [hpos] with x hx
    rw [hagree _ ?_, axis_imaginary_step]
    intro heq
    have hi := congrArg Complex.im heq
    simp [imaginary] at hi
    linarith
  have hnorm : Tendsto (fun x : ℝ => ‖imaginary x⁻¹‖) l atTop := by
    apply tendsto_inv_nhdsGT_zero.congr'
    filter_upwards [hpos] with x hx
    rw [← dist_zero_right, ← imaginary_zero, dist_imaginary, sub_zero,
      abs_of_pos (inv_pos.mpr hx)]
  have hcompact : Tendsto (fun x : ℝ => imaginary x⁻¹) l (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp hnorm
  have hinfty := tendsto_nhds_unique ((hg.tendsto.comp hreal).congr' hreal_eq)
    (OnePoint.tendsto_coe_infty.comp hcompact)
  have hzero := tendsto_nhds_unique ((hg.tendsto.comp himag).congr' himag_eq)
    (tendsto_const_nhds (x := ((0 : ℂ) : OnePoint ℂ)))
  exact OnePoint.coe_ne_infty (0 : ℂ) (hzero.symm.trans hinfty)

end OMA.P_mse_2668341

open OMA.S_mse_2668341 OMA.P_mse_2668341

theorem OMA.solution : type_of% @OMA.S_mse_2668341.main := by
  refine ⟨?_, fatou_zero_one, ?_, no_continuous_sphere_extension⟩
  · intro D t ht
    refine ⟨isOpen_interior, isOpen_interior.isClosed_compl, fun z hz => fatou_of_step hz,
      fun hs hc z hz => ?_⟩
    change (step D t z ∉ fatou D t) ↔ (z ∉ fatou D t)
    exact not_congr ⟨fatou_of_step hz, fatou_step ht hs hc⟩
  · simp [julia, fatou_zero_one]
